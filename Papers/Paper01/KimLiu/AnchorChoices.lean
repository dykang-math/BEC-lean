module

public import Papers.Paper01.KimLiu.EligibleClusters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Regular
variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {R : SimpleGraph I} {U : I → Finset W}
  {X S A D : Finset V} {i : I} {x y z : V}
  {d n m k c a r t M K J Z : ℕ} {δ ε η p e γ : ℝ} {f : V → I}

variable {L : V → Finset W} {B : Finset W} {C : Finset I}

theorem ClusterRange.options (h : ClusterRange d k m δ) (ht : k ≤ t + d*m) :
    k ≤ 2*(d+1)*t := by
  have hr : 2*(d*m)+m ≤ 2*k := by
    exact_mod_cast (show 2*((d:ℝ)*m)+m ≤ 2*k by linarith only [h.room])
  apply h.upper.trans
  rw [mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fintype V] in
theorem light_choice (b : ClusterRange d (Fintype.card I) m δ)
    (ht : Fintype.card I ≤ C.card + d*m) (f : V → I)
    (ha : 4*((d:ℝ)+1)*X.card ≤ γ*Fintype.card I*c)
    (hc : 2 ≤ γ*c) :
    ∃ i ∈ C, (population X f {i}:ℝ)+1 ≤ γ*c := by
  have hl : Finset.Nonempty C := Finset.card_pos.mp (by have := b.large;omega)
  have h₁ : (Fintype.card I:ℝ) ≤ 2*((d:ℝ)+1)*C.card := by exact_mod_cast b.options ht
  have he : (X.card:ℝ) ≤ C.card*(γ*c-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*((d:ℝ)+1) by positivity)
    linarith only [ha,mul_le_mul_of_nonneg_right h₁ (by linarith only [hc] : 0 ≤ γ*c),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*((d:ℝ)+1)*C.card by positivity)]
  have hh : ∑ i ∈ C, (population X f {i}:ℝ) ≤ ∑ _i ∈ C, (γ*c-1) := by
    rw [sum_population,Finset.sum_const,nsmul_eq_mul]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans he
  obtain ⟨i,hi,hh⟩ := Finset.exists_le_of_sum_le hl hh
  exact ⟨i,hi,by linarith only [hh]⟩

omit [Fintype W] in
theorem anchor_options (hd : H.maxDegree ≤ d) (ha : Disjoint S X)
    (hu : C.card ≤ (H.neighborFinset x ∩ S).card*m)
    (hm : ∀ i T, miss R i T ≤ m) (f : V → I) :
    Fintype.card I ≤
      (commonIn R ((H.neighborFinset x ∩ X).image f) (Finset.univ \ C)).card + d*m := by
  have hh := common_lower_uniform R (S := Finset.univ \ C)
    (U := (H.neighborFinset x ∩ X).image f) (fun i _ => hm i _)
  have hg : (H.neighborFinset x ∩ S).card + (H.neighborFinset x ∩ X).card ≤ d := by
    rw [← Finset.card_union_of_disjoint (ha.mono Finset.inter_subset_right
      Finset.inter_subset_right)]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left)).trans ((H.degree_le_maxDegree _).trans hd)
  have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  rw [Finset.card_univ] at ht
  have he := Nat.mul_le_mul_right m hg
  rw [add_mul] at he
  have hle := Nat.mul_le_mul_right m (Finset.card_image_le (s := H.neighborFinset x ∩ X) (f := f))
  omega

end Papers.Paper01.KimLiu
