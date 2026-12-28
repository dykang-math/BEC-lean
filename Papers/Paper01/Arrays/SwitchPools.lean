module

public import Papers.Paper01.Arrays.SwitchScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}


def centers (A : Problem L) (M : Finset (P × X)) (ζ ζ' t : ℝ) (j : J) (e : P × X) :=
  A.middle M ζ ζ' j \ (badLeft A M ζ ζ' t j e ∪ badRight A M ζ ζ' t j e)

theorem mem_centers :
    f ∈ centers A M ζ ζ' t j e ↔ f ∈ A.middle M ζ ζ' j ∧
    t * ζ^2 * size L j ≤ ((leftPool A M j e f).card : ℝ) ∧
    t * ζ'^2 * size L j ≤ ((rightPool A M j e f).card : ℝ) := by
  simp only [centers,badLeft,badRight,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
  by_cases h : f ∈ A.middle M ζ ζ' j <;> simp [h,not_or]

theorem center_sub : centers A M ζ ζ' t j e ⊆ M ∩ square L j :=
  Finset.sdiff_subset.trans (A.middle_subset _ _ _ _)

theorem left_sub : leftPool A M j e f ⊆ M ∩ square L j :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem right_sub : rightPool A M j e f ⊆ M ∩ square L j :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem Retained.centers_lower [Fintype X] [Fintype J]
    (h : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (hs : SwitchScale c₁ c C t ζ ζ')
    (he : e ∈ square L j) :
    t * ζ * ζ' * size L j ≤ ((centers A M ζ ζ' t j e).card : ℝ) := by
  have hm := h.partialMatching
  have hv := ((feasible_iff _ _).mp h.feasible).1
  obtain ⟨hr,hc⟩ := h.free_le hg j
  have ht := h.free j
  have hq := hg.2.2.2.2.1
  have ha : ((badLeft A M ζ ζ' t j e).card : ℝ) ≤ t * ζ * ζ' * size L j := by
    refine hs.exception hq (size_pos L j) (Nat.cast_nonneg _) ?_
      (ht.badLeft_cut hm hv t e)
    apply (ht.rows _ (Finset.mem_product.mp he).2).trans
    apply (Nat.cast_le.mpr (row_le_first A M he)).trans
    rw [Nat.cast_add]
    exact add_le_add le_rfl hc
  have hb : ((badRight A M ζ ζ' t j e).card : ℝ) ≤ t * ζ' * ζ * size L j := by
    refine hs.flip.exception (by rw [min_comm]; exact hq) (size_pos L j)
      (Nat.cast_nonneg _) ?_ (ht.badRight_cut hm hv t e)
    apply (ht.cols _ (Finset.mem_product.mp he).1).trans
    apply (Nat.cast_le.mpr (col_le_last A M he)).trans
    rw [Nat.cast_add]
    exact add_le_add le_rfl hr
  have hi : A.middle M ζ ζ' j ⊆ centers A M ζ ζ' t j e ∪
      (badLeft A M ζ ζ' t j e ∪ badRight A M ζ ζ' t j e) := by
    intro f hf
    rw [centers, Finset.mem_union, Finset.mem_sdiff]
    exact or_iff_not_imp_right.mpr (fun hn => ⟨hf,hn⟩)
  have hu := (Finset.card_le_card hi).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hv' := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add,Nat.cast_add] at hv'
  have hx := mul_le_mul_of_nonneg_right (show 3*t ≤ c by linarith only [hs.small,hs.pos])
    (mul_nonneg (mul_nonneg hs.left.le hs.right.le) (size_pos L j).le)
  linarith only [hv',ha,hb,ht.middle,hx]

end Papers.Paper01.Arrays
