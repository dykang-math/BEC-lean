module

public import Papers.Paper01.Many.JointBounds
public import Papers.Paper01.Both.Bans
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

theorem Hierarchy.unit_rate (h : Hierarchy k ε β α ξ) : 2*rate ε*ξ^25 ≤ 1 := by
  have he : 2*ξ ≤ ε^15 := by
    linarith only [h.xi_beta,h.fast,h.beta,
      pow_le_pow_of_le_one h.pos.le h.one (by decide : 15 ≤ 100)]
  rw [rate,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (pow_pos h.pos 15)]
  linarith only [he,pow_le_of_le_one h.xi.le h.xi_one (by decide : 25 ≠ 0)]

theorem Hierarchy.cost (h : Hierarchy k ε β α ξ) :
    1000000*α*rate ε^2 ≤ ξ^25000 * β^8 := by
  rw [rate_sq,← div_eq_mul_inv,div_le_iff₀ (pow_pos h.pos 30)]
  have hx : ξ ≤ ε^30 :=
    (h.xi_beta.trans h.upper).trans (pow_le_pow_of_le_one h.pos.le h.one (by decide))
  apply le_trans (b := ξ^25009)
  · linarith only [h.lower_sep (by decide : 25009 ≤ 30000), h.alpha]
  rw [show 25009 = (25000+8)+1 from rfl,pow_succ,pow_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.xi.le h.xi_beta 8) (pow_pos h.xi _).le) hx h.xi.le
      (mul_pos (pow_pos h.xi _) (pow_pos h.beta _)).le

theorem Scene.extra_cost (h : Scene k n ε β α ξ f g) :
    2*α*rate ε*width G ≤ (ξ^25)^1000 * jointCap ξ g := by
  have hr := h.range.scale_left.rate_ge
  have hl : 2*α*rate ε ≤ ξ^25000 * β^8 := by
    apply le_trans _ h.range.cost
    have hh : 2*rate ε ≤ 1000000*rate ε^2 := by
      linarith only [hr,one_le_pow₀ hr (n := 2),le_self_pow₀ hr (by decide : 2 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left hh h.range.alpha.le]
  apply (mul_le_mul_of_nonneg_right hl (width_pos G).le).trans
  rw [mul_assoc,← pow_mul]
  exact mul_le_mul_of_nonneg_left h.cap_lo (pow_pos h.range.xi 25000).le

theorem Scene.color_cost (h : Scene k n ε β α ξ f g) :
    1000*α*rate ε^2*width G*width F ≤ ξ^25*Fintype.card g.Node := by
  have hl : 1000*α*rate ε^2 ≤ ξ^25 * β^8 := by
    linarith only [h.range.cost,mul_pos h.range.alpha (pow_pos
      (zero_lt_one.trans_le h.range.scale_left.rate_ge) 2),
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one h.range.xi.le h.range.xi_one (by decide : 25 ≤ 25000))
        (pow_pos h.range.beta 8).le]
  rw [mul_assoc (1000*α*rate ε^2)]
  apply (mul_le_mul_of_nonneg_right hl (mul_pos (width_pos G) (width_pos F)).le).trans
  rw [mul_assoc,← mul_assoc (β^8)]
  exact mul_le_mul_of_nonneg_left h.units_area (pow_pos h.range.xi 25).le

theorem Scene.side_cost (h : Scene k n ε β α ξ f g) :
    4*ξ^2*n ≤ (β^8/2)^5 * Fintype.card g.Node /4 := by
  have hl : 4*ξ^2 ≤ β^48/64 := by
    linarith only [h.range.middle_sep (by decide : 48 ≤ 100), h.range.xi,
      pow_le_of_le_one h.range.xi.le h.range.xi_one (by decide : 2 ≠ 0)]
  apply (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)).trans
  linarith only [mul_le_mul_of_nonneg_left h.units_large (pow_pos h.range.beta 40).le]

end Papers.Paper01.Many
