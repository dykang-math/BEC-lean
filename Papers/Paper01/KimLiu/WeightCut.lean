module

public import Papers.Paper01.KimLiu.InteriorReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

/-- A small exceptional set, retaining a strict count for the greedy step. -/
theorem loss_count (f : W → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x)
    (hd : ∑ x ∈ S, f x ≤ D) (hm : 0 < m) (hr : (m:ℝ) ≤ C*z) :
    (S.filter fun x => C*D < m*f x).card < z := by
  have hz : 0 < z := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hr
    omega
  let E := S.filter fun x => C*D < m*f x
  have hs : E ⊆ S := Finset.filter_subset _ _
  by_contra! he
  have hk : z ≤ E.card := he
  have hp : 0 ≤ C := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (show 0 < (z:ℝ) by positivity)
    linarith
  have hD := (Finset.sum_nonneg hf).trans hd
  have hsub : ∑ x ∈ E, f x ≤ D := (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun x hx _ => hf x hx)).trans hd
  have hh : ∑ _ ∈ E, C*D < ∑ x ∈ E, m*f x :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hz.trans_le hk)) fun x hx =>
      (Finset.mem_filter.mp hx).2
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
  have le : (m:ℝ) ≤ C*E.card := hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hp)
  linarith only [hh,mul_le_mul_of_nonneg_right le hD,
    mul_le_mul_of_nonneg_left hsub (show (0:ℝ) ≤ m by positivity)]

theorem weight_cut (hl : ∑ x ∈ S, max (a-w x) 0 ≤ D)
    (hm : 0 < m) (hr : (m:ℝ) ≤ C*z) :
    ∃ T ⊆ S, S.card < T.card + z ∧ ∀ x ∈ T, m*a ≤ m*w x + C*D := by
  let E := S.filter fun x => C*D < m*max (a-w x) 0
  have he : E.card < z := loss_count (fun x => max (a-w x) 0)
    (fun _ _ => le_max_right _ _) hl hm hr
  have hh := Finset.card_sdiff_add_card_eq_card (show E ⊆ S from Finset.filter_subset _ _)
  refine ⟨S \ E,Finset.sdiff_subset,by omega,fun x hx => ?_⟩
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  have hh : (m:ℝ)*max (a-w x) 0 ≤ C*D := le_of_not_gt fun h =>
    hn (Finset.mem_filter.mpr ⟨hx,h⟩)
  linarith [mul_le_mul_of_nonneg_left (le_max_left (a-w x) 0) (Nat.cast_nonneg (α := ℝ) m)]

/-- Extend any clique, using a common pool of candidates. -/
theorem pool_extend (hu : U ⊆ S) (hcl : G.IsNClique k U)
    (hd : ∀ x ∈ S, miss G x T ≤ m) (ht : T ⊆ S)
    (hsize : ∀ i < k+r, i*m < T.card) :
    ∃ L : Finset W, L ⊆ T ∧ Disjoint U L ∧ L.card = r ∧ G.IsNClique (k+r) (U ∪ L) := by
  induction r with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp,rfl,by simpa⟩
  | succ r ih =>
    obtain ⟨L,hs,he,hc,hh⟩ := ih fun i hi => hsize i (by omega)
    have h := common_lower_uniform G (U := U ∪ L)
      fun x hx => hd x (Finset.union_subset hu (hs.trans ht) hx)
    rw [hh.card_eq] at h
    have := hsize (k+r) (by omega)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (commonIn G (U ∪ L) T).card by omega)
    obtain ⟨hx,ha⟩ := mem_commonIn.mp hx
    have hn : x ∉ U ∪ L := fun hm => (ha x hm).ne rfl
    have hx' : x ∉ L := fun h => hn (Finset.mem_union_right _ h)
    refine ⟨insert x L,Finset.insert_subset hx hs,?_,by rw [Finset.card_insert_of_notMem hx',hc],?_⟩
    · exact Finset.disjoint_right.mpr fun y hy h => (Finset.mem_insert.mp hy).elim
        (fun e => hn (Finset.mem_union_left _ (e ▸ h))) fun h' => Finset.disjoint_left.mp he h h'
    rw [Finset.union_insert,← add_assoc]
    refine G.isNClique_iff.mpr ⟨?_,by rw [Finset.card_insert_of_notMem hn,hh.card_eq]⟩
    rw [Finset.coe_insert]
    exact (G.isNClique_iff.mp hh).1.insert fun y hy _ => ha y hy

end Papers.Paper01.KimLiu
