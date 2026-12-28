module

public import Papers.Paper01.Arrays.SwitchBatch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}
  {u v : Switch P X} {D : Menu P X}

variable {U : Finset (P × X)}
variable {F : ↥H → Menu P X}

/-- A uniform coefficient for either charging a test or charging a removal. -/
def switchCost (C t : ℝ) := 6*C/t + 40*C/t^2

theorem switchCost_pos (hC : 0 < C) (ht : 0 < t) : 0 < switchCost C t := by
  unfold switchCost
  positivity

theorem cost_outer {z w : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hz : 0 < z) (hz' : z ≤ w) (hw : w ≤ 1) :
    2 / (t * z^2) * (C * z^5) ≤ 2*C/t * w := by
  calc
    _ = 2*C/t * z^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one hz.le (hz'.trans hw) (by decide : 3 ≠ 0)).trans hz') (by positivity)

theorem cost_inner {z w r : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hz : 0 < z) (hz' : z ≤ w) (hr : r ≤ 10) :
    4 / (t * z^2)^2 * (C * z^5 * r) ≤ 40*C/t^2 * w := by
  calc
    _ ≤ 4 / (t * z^2)^2 * (C * z^5 * 10) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
        (by positivity)
    _ = 40*C/t^2 * z := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz' (by positivity)

variable [Fintype X] [Fintype J]

theorem Batch.test_cost (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (ht : 0 < t) (hC : 0 < C) (hz : max ζ ζ' ≤ 1)
    (h₂ : A2 L (enlarged A T) q) (hu : U ∈ enlarged A T) :
    (∑ i, freq (options A F i) (fun u => (U ∩ added i.val u).Nonempty)) ≤
      switchCost C t * max ζ ζ' := by
  have hh := h₂ U hu
  apply (h.sum_hits hr hg ht hu hh.1).trans
  rw [hg.2.2.2.2.1]
  apply (add_le_add (add_le_add
    (cost_outer hC ht hg.1 (le_max_left _ _) hz)
    (cost_outer hC ht hg.2.2.1 (le_max_right _ _) hz))
    (cost_inner hC ht (lt_min hg.1 hg.2.2.1) (show min ζ ζ' ≤ max ζ ζ' from min_le_max) hh.2.1)).trans
  have hw := hg.1.trans_le (le_max_left ζ ζ')
  unfold switchCost
  have ha : 0 ≤ C/t * max ζ ζ' := by positivity
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha]

theorem Batch.remove_cost (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (ht : 0 < t) (hC : 0 < C) (hz : max ζ ζ' ≤ 1)
    (a : P × X) :
    (∑ i, freq (options A F i) (fun u => a ∈ removed u)) ≤
      switchCost C t * max ζ ζ' := by
  apply (h.sum_removal hr hg ht a).trans
  have ha := lt_min hg.1 hg.2.2.1
  have hw := ha.trans_le (show min ζ ζ' ≤ max ζ ζ' from min_le_max)
  have hu := (show min ζ ζ' ≤ max ζ ζ' from min_le_max).trans hz
  calc
    _ = 6*C/t * min ζ ζ' ^ 3 := by rw [hg.2.2.2.2.1]; field_simp
    _ ≤ 6*C/t * max ζ ζ' := mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one ha.le hu (by decide : 3 ≠ 0)).trans min_le_max) (by positivity)
    _ ≤ _ := by
      unfold switchCost
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hw.le

end Papers.Paper01.Arrays
