module

public import Papers.Paper01.KimLiu.WeightBands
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

omit [DecidableRel G.Adj] in
theorem CliqueCap.at_vertex {x : W} (h : CliqueCap G S (k+1) w M)
    (hx : x ∈ S) (hs : T ⊆ S) (ha : ∀ y ∈ T, G.Adj x y) :
    CliqueCap G T k w (M-w x) := by
  intro A hA hc
  have hh : x ∉ A := fun he => (ha _ (hA he)).ne rfl
  have he : G.IsNClique (k+1) (insert x A) := by
    refine G.isNClique_iff.mpr ⟨?_,by rw [Finset.card_insert_of_notMem hh,hc.card_eq]⟩
    rw [Finset.coe_insert]
    exact (G.isNClique_iff.mp hc).1.insert fun y hy _ => ha y (hA hy)
  have := h _ (Finset.insert_subset hx (hA.trans hs)) he
  rw [Finset.sum_insert hh] at this
  linarith

/-- A dual bound with a quantitative stability term. If the best clique is
    close to the sum divided by m, nearly all weights are close to the maximum. -/
theorem weighted_gap (hm : 0 < m) (hz : m ≤ R*z)
    (hn : S.card + e = (k+1)*m) (he : 2*e ≤ m)
    (hd : ∀ x ∈ S, miss G x S ≤ m) (hr : Robust G m z S)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hcap : CliqueCap G S (k+1) w M)
    {x} (hx : x ∈ S) (hmax : ∀ y ∈ S, w y ≤ w x) :
    0 ≤ (m:ℝ)*M - ∑ y ∈ S, w y ∧
      ∑ y ∈ S, max (w x - w y) 0 ≤ lossFactor R k * (m*M - ∑ y ∈ S, w y) := by
  induction k generalizing S M x with
  | zero =>
    have hh : w x ≤ M := by
      simpa using hcap {x} (Finset.singleton_subset_iff.mpr hx)
        (by simp [SimpleGraph.isNClique_iff])
    have h₁ : (S.card:ℝ)*w x ≤ m*M :=
      mul_le_mul (by exact_mod_cast (show S.card ≤ m by simpa using (le_trans
        (Nat.le_add_right S.card e) hn.le))) hh (hw _ hx) (Nat.cast_nonneg _)
    have h₂ : ∑ y ∈ S, max (w x-w y) 0 = (S.card:ℝ)*w x - ∑ y ∈ S, w y := by
      rw [Finset.sum_congr rfl (fun y hy => max_eq_left (sub_nonneg.mpr (hmax y hy))),
        Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    have hp : 0 ≤ ∑ y ∈ S, max (w x-w y) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    rw [h₂,lossFactor,one_mul]
    constructor <;> linarith only [h₁,h₂,hp]
  | succ k ih =>
    have h₀ := hits_miss G x S
    have h₁ := hd x hx
    have hm' := Nat.le_mul_of_pos_left m (Nat.succ_pos k)
    have heq : S.card = (k+1)*m - e + m := by
      rw [show (k+1+1)*m = (k+1)*m+m by ring] at hn
      change m ≤ (k+1)*m at hm'
      omega
    obtain ⟨B,hb,hc⟩ := Finset.exists_subset_card_eq
      (show (k+1)*m-e ≤ hitsIn G x S by omega)
    have hs : B ⊆ S := hb.trans (Finset.filter_subset _ _)
    have hp : 0 < B.card := by
      change m ≤ (k+1)*m at hm'
      omega
    obtain ⟨y,hy,hy'⟩ := Finset.exists_max_image B w (Finset.card_pos.mp hp)
    have hsz : B.card + e = (k+1)*m := by
      change m ≤ (k+1)*m at hm'
      omega
    obtain ⟨hi,hj⟩ := ih hsz (fun x hx => (miss_mono G x hs).trans (hd x (hs hx)))
      (hr.inherit hs le_rfl le_rfl) (fun x hx => hw x (hs hx))
      (hcap.at_vertex hx hs (fun _ hu => (Finset.mem_filter.mp (hb hu)).2)) hy hy'
    exact band_loss hm hz hn he hr hd hcap (Finset.sdiff_union_of_subset hs)
      Finset.sdiff_disjoint (by rw [Finset.card_sdiff_of_subset hs]; omega)
      hmax (hw y (hs hy)) (hmax y (hs hy)) hy' hi hj

end Papers.Paper01.KimLiu
