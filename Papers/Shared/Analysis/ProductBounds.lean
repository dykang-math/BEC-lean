module

public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Group.Defs

@[expose] public section

namespace Papers.Shared

/-- Extract a strict lower bound on one factor using an upper bound on the other. -/
theorem factor_lower_of_product_lt {α : Type*} [Semigroup α] [Zero α] [Preorder α]
    [PosMulMono α] [MulPosReflectLT α] {c x y X Y z : α}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hY : 0 ≤ Y) (hy : y ≤ Y)
    (hXY : X * Y ≤ z) (h : c * z < x * y) : c * X < x := by
  apply lt_of_mul_lt_mul_right _ hY
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hXY hc).trans_lt h).trans_le
    (mul_le_mul_of_nonneg_left hy hx)

end Papers.Shared
