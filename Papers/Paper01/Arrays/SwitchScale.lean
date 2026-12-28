module

public import Papers.Paper01.Arrays.BadCenters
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


/-- A single absolute fraction works for the two side pools and the middle.
The last inequality is arranged after fixing all three retention constants. -/
structure SwitchScale (c₁ c C t z w : ℝ) : Prop where
  pos : 0 < t
  unit : t ≤ 1
  small : 4*t ≤ c
  cut : 4*t ≤ c₁*c
  main : 0 < c₁
  left : 0 < z
  right : 0 < w
  left_le : z ≤ 1
  right_le : w ≤ 1
  loss : C * min z w ≤ t ^ 2

variable {z w m : ℝ}

theorem SwitchScale.flip (h : SwitchScale c₁ c C t z w) : SwitchScale c₁ c C t w z :=
  ⟨h.pos,h.unit,h.small,h.cut,h.main,h.right,h.left,h.right_le,h.left_le,
    by rw [min_comm]; exact h.loss⟩

theorem SwitchScale.loss_bound (h : SwitchScale c₁ c C t z w)
    (hq : q = min z w ^ 5) :
    C * q ≤ t ^ 2 * z ^ 3 * w := by
  have ha := lt_min h.left h.right
  calc
    C * q = C * min z w * ((min z w)^3 * min z w) := by rw [hq]; ring
    _ ≤ t ^ 2 * (z^3 * w) := by
      apply mul_le_mul h.loss _ (by positivity) (sq_nonneg _)
      exact mul_le_mul (pow_le_pow_left₀ ha.le (min_le_left _ _) 3)
        (min_le_right _ _) ha.le (pow_nonneg h.left.le _)
    _ = _ := (mul_assoc _ _ _).symm

theorem SwitchScale.outer_bound (h : SwitchScale c₁ c C t z w)
    (hq : q = min z w ^ 5) :
    C * q ≤ c / 2 * z := by
  have hz := h.left
  apply (h.loss_bound hq).trans
  calc
    _ ≤ t * z * 1 :=
      mul_le_mul (mul_le_mul (pow_le_of_le_one h.pos.le h.unit (by decide : 2 ≠ 0))
        (pow_le_of_le_one hz.le h.left_le (by decide : 3 ≠ 0))
        (by positivity) h.pos.le) h.right_le h.right.le (mul_nonneg h.pos.le hz.le)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith [h.small,h.pos]) hz.le

/-- Exception count from the rectangle estimate. The argument also allows
an empty set of exceptions. -/
theorem SwitchScale.exception (h : SwitchScale c₁ c C t z w)
    (hq : q = min z w ^ 5) (hm : 0 < m) {u b : ℝ}
    (hb : 0 ≤ b) (hu : c * z * m ≤ u + C * q * m)
    (hcut : c₁ * z * u * b - C * q * m^2 ≤ b * (t * z^2 * m)) :
    b ≤ t * z * w * m := by
  have hz := h.left
  have ht := h.pos
  have hmain := h.main
  have hpool : c/2 * z * m ≤ u := by
    linarith only [hu, mul_le_mul_of_nonneg_right (h.outer_bound hq) hm.le]
  have hf : 2 * (t * z^2 * m) ≤ c₁ * z * u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hpool (show 0 ≤ c₁ * z by positivity))
    linarith only [mul_le_mul_of_nonneg_right h.cut (show 0 ≤ z^2*m by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < t * z^2 * m by positivity)
  calc
    _ ≤ C * q * m^2 := by linarith only [hcut,mul_le_mul_of_nonneg_right hf hb]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right (h.loss_bound hq) (sq_nonneg m))
      exact le_of_eq (by ring)

end Papers.Paper01.Arrays
