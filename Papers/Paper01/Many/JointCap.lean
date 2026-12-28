module

public import Papers.Paper01.Many.GridTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

def jointCap (ξ : ℝ) (g : Frame F ε) : ℝ :=
  (1 + ξ^25/100) * Fintype.card g.Node / width F

theorem joint_product :
    jointCap ξ g * width F = (1+ξ^25/100)*Fintype.card g.Node :=
  div_mul_cancel₀ _ (width_pos F).ne'

theorem Scene.cap_lo (h : Scene k n ε β α ξ f g) :
    β^8*width G ≤ jointCap ξ g := by
  apply le_of_mul_le_mul_right _ (width_pos F)
  rw [joint_product]
  apply h.units_area.trans
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right
    (div_nonneg (pow_pos h.range.xi 25).le (by norm_num)))

theorem Scene.cap_hi (h : Scene k n ε β α ξ f g) : jointCap ξ g ≤ 2*width G := by
  apply le_of_mul_le_mul_right _ (width_pos F)
  rw [joint_product]
  have he : 1+ξ^25/100 ≤ 11/10 := by
    linarith only [pow_le_one₀ h.range.xi.le h.range.xi_one (n := 25)]
  have hl := Nat.cast_le (α := ℝ) |>.mpr h.units_right
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (Fintype.card g.Node)),
    hl,h.order_hi,mul_le_mul_of_nonneg_right h.range.alpha_small
      (mul_pos (width_pos G) (width_pos F)).le,mul_pos (width_pos G) (width_pos F)]

theorem Scene.reserve_error (h : Scene k n ε β α ξ f g) :
    1000*ξ^30*width G*width F ≤ ξ^25*Fintype.card g.Node := by
  have he : 1000*ξ^5 ≤ β^8 := by
    linarith only [h.range.middle_sep (by decide : 8 ≤ 100),h.range.xi,
      pow_le_of_le_one h.range.xi.le h.range.xi_one (by decide : 5 ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left h.units_area (pow_pos h.range.xi 25).le,
    mul_le_mul_of_nonneg_right he (mul_pos (pow_pos h.range.xi 25)
      (mul_pos (width_pos G) (width_pos F))).le]

theorem Scene.shift_error (h : Scene k n ε β α ξ f g) :
    1000*α*width G ≤ ξ^30*width G := by
  linarith only [mul_le_mul_of_nonneg_right (h.range.lower_sep (by decide : 30 ≤ 30000))
    (width_pos G).le,mul_pos h.range.alpha (width_pos G)]

theorem Grid.clique_cap (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (v i:ℝ) ≤ jointCap ξ g := by
  apply le_of_mul_le_mul_right _ (width_pos F)
  rw [joint_product]
  linarith only [m.normalized i,m.scene.reserve_error,
    mul_le_mul_of_nonneg_right m.scene.shift_error (width_pos F).le,
    mul_pos (mul_pos m.scene.range.alpha (width_pos G)) (width_pos F)]

theorem Scene.remainder_cap (h : Scene k n ε β α ξ f g) :
    (gap f g:ℝ)+ξ^30*width G ≤ jointCap ξ g := by
  apply le_of_mul_le_mul_right _ (width_pos F)
  rw [joint_product]
  have hh := (Nat.cast_le (α := ℝ)).mpr h.units_gap
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  change (gap f g:ℝ)*width F ≤ _ at hh
  have hl : 1 ≤ width F := Nat.one_le_cast.mpr (Nat.succ_pos _)
  linarith only [hh,h.reserve_error,mul_le_mul_of_nonneg_right h.shift_error (width_pos F).le,
    mul_le_mul_of_nonneg_right (h.range.room h.real_width) (width_pos F).le,hl]

theorem Grid.remaining (m : Grid k n ε β α ξ f g T b X O v)
    {A : Finset f.Node} (ha : A ∈ watched f T) :
    ((A ∩ f.image X).card:ℝ) ≤ jointCap ξ g :=
  (m.cols.uncolored A ha).trans m.scene.remainder_cap

end Papers.Paper01.Many
