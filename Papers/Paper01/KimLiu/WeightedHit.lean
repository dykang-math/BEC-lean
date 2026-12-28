module

public import Papers.Paper01.KimLiu.CliqueWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

/-- Weighted pigeonhole principle for candidates shared by many tests. -/
theorem weighted_hit (hs : S.Nonempty) (hl : 0 < l) (hk : S.card ≤ K*l)
    (hp : ∀ i ∈ I, 0 ≤ p i)
    (A : J → Finset W) (ha : ∀ i ∈ I, A i ⊆ S) (hc : ∀ i ∈ I, l ≤ (A i).card) :
    ∃ x ∈ S, ∃ T ⊆ I, (∀ i ∈ T, x ∈ A i) ∧
      ∑ i ∈ I, p i ≤ (K:ℝ)*∑ i ∈ T, p i := by
  let b (x : W) := ∑ i ∈ I, if x ∈ A i then p i else 0
  obtain ⟨x,hx,hb⟩ := Finset.exists_max_image S b hs
  have hsum : (l:ℝ)*(∑ i ∈ I, p i) ≤ ∑ x ∈ S, b x := by
    unfold b
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have he : (S.filter fun x => x ∈ A i) = A i := by
      ext y
      exact Finset.mem_filter.trans ⟨And.right,fun hy => ⟨ha i hi hy,hy⟩⟩
    rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i hi) (hp i hi)
  refine ⟨x,hx,I.filter (fun i => x ∈ A i),Finset.filter_subset _ _,
    fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  have hn : 0 ≤ b x := Finset.sum_nonneg fun i hi => by split; exact hp i hi; exact le_rfl
  have hh := hsum.trans (Finset.sum_le_sum hb)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  rw [Finset.sum_filter]
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ) by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ K*(l:ℝ) by exact_mod_cast hk) hn).trans
    (by change (K:ℝ)*l*b x ≤ l*(K*b x); exact le_of_eq (by ring)))

theorem Robust.thick (hr : Robust G m (4*l) S)
    (hs : A ⊆ S) (hn : m ≤ A.card + 2*l) :
    l ≤ (A.filter fun x => l ≤ hitsIn G x A).card := by
  let T := A.filter fun x => l ≤ hitsIn G x A
  by_contra! h
  change T.card < l at h
  have hh := Finset.le_card_sdiff T A
  apply hr (A \ T) (Finset.sdiff_subset.trans hs)
  refine ⟨by omega,fun x hx => ?_⟩
  have hl : hitsIn G x A < l := lt_of_not_ge fun h => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h⟩)
  exact (hitsIn_mono G x Finset.sdiff_subset).trans (by omega)

theorem weighted_edge (hl : 0 < l) (hm : 4*l ≤ m)
    (hk : S.card ≤ K*l) (hs : 2*m ≤ S.card + 2*l)
    (hd : ∀ x ∈ S, miss G x S ≤ m) (hr : Robust G m (4*l) S)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hv : ∀ i ∈ I, miss G (v i) S ≤ m) :
    ∃ U ⊆ S, G.IsNClique 2 U ∧ ∃ J' ⊆ I, (∀ i ∈ J', ∀ x ∈ U, G.Adj (v i) x) ∧
      ∑ i ∈ I, p i ≤ (K:ℝ)^2*∑ i ∈ J', p i := by
  let A i := S.filter (G.Adj (v i))
  let B i := (A i).filter fun x => l ≤ hitsIn G x (A i)
  have hc (i) (hi : i ∈ I) : l ≤ (B i).card := by
    apply hr.thick (Finset.filter_subset _ _)
    have := hits_miss G (v i) S
    have := hv i hi
    change m ≤ hitsIn G (v i) S + _
    omega
  obtain ⟨x,hx,L,hL,hx',hq⟩ := weighted_hit (Finset.card_pos.mp (by omega)) hl hk hp B
    (fun _ _ => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hc
  let T := S.filter (G.Adj x)
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < hitsIn G x S
    have := hits_miss G x S
    have := hd x hx
    omega
  obtain ⟨y,hy,J',hJ,hy',hq'⟩ := weighted_hit hT hl
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans hk)
    (fun i hi => hp i (hL hi)) (fun i => (A i).filter (G.Adj x))
    (fun _ _ => Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    (fun i hi => (Finset.mem_filter.mp (hx' i hi)).2)
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hy
  refine ⟨{x,y},Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
    G.isNClique_iff.mpr ⟨?_,Finset.card_pair ha.ne⟩,J',hJ.trans hL,?_,?_⟩
  · rw [Finset.coe_insert,Finset.coe_singleton]
    exact SimpleGraph.isClique_pair.mpr fun _ => ha
  · intro i hi u hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hx' i (hJ hi))).1).2
    rw [Finset.mem_singleton.mp h]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hy' i hi)).1).2
  rw [sq,mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left hq' (by positivity))

end Papers.Paper01.KimLiu
