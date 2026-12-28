module

public import Papers.Paper01.Many.Hierarchy
public import Papers.Paper01.Parts.Shortfalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

theorem Hierarchy.upper (h : Hierarchy k ε β α ξ) : β ≤ ε^100 := by
  linarith only [h.fast,h.beta]

theorem Hierarchy.alpha_le (h : Hierarchy k ε β α ξ) : α ≤ ε^100 :=
  h.alpha_xi.trans (h.xi_beta.trans h.upper)

theorem Hierarchy.xi_pow (h : Hierarchy k ε β α ξ) : ξ^3 ≤ ε^100 :=
  (pow_le_of_le_one h.xi.le h.xi_one (by decide)).trans (h.xi_beta.trans h.upper)

theorem Hierarchy.scale_left (h : Hierarchy k ε β α ξ) : Scale ε (α^2) :=
  scale_of_pow h.pos (h.small.trans (by norm_num)) (pow_pos h.alpha _)
    ((pow_le_of_le_one h.alpha.le h.alpha_one (by decide)).trans h.alpha_le)

theorem Hierarchy.scale_right (h : Hierarchy k ε β α ξ) : Scale ε (ξ^4) :=
  scale_of_pow h.pos (h.small.trans (by norm_num)) (pow_pos h.xi _)
    ((pow_le_pow_of_le_one h.xi.le h.xi_one (by decide : 3 ≤ 4)).trans h.xi_pow)

theorem Hierarchy.four_beta (h : Hierarchy k ε β α ξ) : 4*β ≤ ε := by
  linarith only [h.fast,h.beta,pow_le_of_le_one h.pos.le h.one (by decide : 100 ≠ 0)]

theorem Hierarchy.left_limit (h : Hierarchy k ε β α ξ) :
    4 * α^2 / ε ≤ α ∧ α ≤ ε^60 := by
  refine ⟨(div_le_iff₀ h.pos).mpr ?_,h.alpha_le.trans
    (pow_le_pow_of_le_one h.pos.le h.one (by decide))⟩
  have hb : 4*α ≤ ε := by linarith only [h.four_beta,h.alpha_xi,h.xi_beta]
  linarith only [mul_le_mul_of_nonneg_right hb h.alpha.le]

theorem Hierarchy.right_limit (h : Hierarchy k ε β α ξ) :
    4 * ξ^4 / ε ≤ ξ^3 ∧ ξ^3 ≤ ε^60 := by
  refine ⟨(div_le_iff₀ h.pos).mpr ?_,h.xi_pow.trans
    (pow_le_pow_of_le_one h.pos.le h.one (by decide))⟩
  have hb : 4*ξ ≤ ε := by linarith only [h.four_beta,h.xi_beta]
  linarith only [mul_le_mul_of_nonneg_right hb (pow_pos h.xi 3).le]

theorem Hierarchy.lower_sep (h : Hierarchy k ε β α ξ) {r : ℕ} (hr : r ≤ 30000) :
    100000000 * α ≤ ξ^r := h.low.trans (pow_le_pow_of_le_one h.xi.le h.xi_one hr)

theorem Hierarchy.middle_sep (h : Hierarchy k ε β α ξ) {r : ℕ} (hr : r ≤ 100) :
    100000000 * ξ ≤ β^r := h.mid.trans (pow_le_pow_of_le_one h.beta.le h.beta_one hr)

theorem Hierarchy.slack_small (h : Hierarchy k ε β α ξ) : 2 * delta (k-1) ≤ α := by
  have hu := pow_le_pow_of_le_one h.alpha.le h.alpha_one (by decide : 2 ≤ 4)
  linarith only [hu,h.close,h.alpha,mul_le_mul_of_nonneg_right h.alpha_small h.alpha.le]

end Papers.Paper01.Many
