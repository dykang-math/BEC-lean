module

public import Papers.Paper01.Many.JointDegree
public import Papers.Paper01.GraphLemmaStatements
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

open Filter

theorem Hierarchy.zeta (h : Hierarchy k ε β α ξ) : ξ^5 ≤ β^8/2 := by
  linarith only [h.middle_sep (by decide : 8 ≤ 100), h.xi,
    pow_le_of_le_one h.xi.le h.xi_one (by decide : 5 ≠ 0)]

theorem Hierarchy.inverse_power (h : Hierarchy k ε β α ξ) :
    (ξ^25)^(-(1000:ℝ)) = (ξ^25000)⁻¹ := by
  rw [Real.rpow_neg (pow_pos h.xi 25).le,show (1000:ℝ) = ((1000:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← pow_mul]

theorem Hierarchy.cap_floor (h : Hierarchy k ε β α ξ) :
    (ξ^25)^(-(1000:ℝ)) ≤ β^8 * k := by
  rw [h.inverse_power,← one_div,div_le_iff₀ (pow_pos h.xi 25000)]
  have hh : α ≤ β^8 * ξ^25000 := by
    apply le_trans (b := ξ^25008)
    · exact (le_mul_of_one_le_left h.alpha.le (by norm_num : (1:ℝ) ≤ 100000000)).trans
        (h.lower_sep (by decide))
    rw [show 25008 = 8+25000 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.xi.le h.xi_beta _) (pow_pos h.xi _).le
  rw [mul_right_comm]
  exact le_trans (by norm_num : (1:ℝ) ≤ 100000000)
    ((h.room le_rfl).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)))

theorem Hierarchy.floor_le (h : Hierarchy k ε β α ξ) :
    (ξ^25)^(-(1000:ℝ)) ≤ (k:ℝ) := h.cap_floor.trans
  (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ h.beta.le h.beta_one))

theorem Hierarchy.small_power (h : Hierarchy k ε β α ξ) :
    (k:ℝ)^(-(1:ℝ)/1000) ≤ ξ^25 := by
  have hp := pow_pos h.xi 25
  apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) h.floor_le
    (by norm_num : -(1:ℝ)/1000 ≤ 0)).trans
  rw [← Real.rpow_mul hp.le,show -(1000:ℝ)*(-1/1000) = 1 by norm_num,Real.rpow_one]

theorem joint_parameters :
    ∀ᶠ k : ℕ in atTop, GraphParameters k ((psi k)^8/2) ((decay 3 k)^5) ((decay 3 k)^25) := by
  filter_upwards [eventually_hierarchy,small_log (by decide : 1 ≤ 2),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with k h hu hl
  have hk : 1 ≤ k := le_trans (by decide) h.count
  change 1 ≤ Real.log (k:ℝ) at hl
  rw [decay_two hk] at hu
  have hm : (psi k)^8/2 ≤ Real.log (k:ℝ) ^ (-(2:ℝ)) := by
    rw [Real.rpow_neg (zero_le_one.trans hl),Real.rpow_two]
    apply le_trans (b := psi k)
    · linarith only [pow_le_of_le_one h.beta.le h.beta_one (by decide : 8 ≠ 0),h.beta]
    exact hu.trans (inv_anti₀ (pow_pos (zero_lt_one.trans_le hl) 2)
      (pow_le_pow_right₀ hl (by decide : 2 ≤ 8)))
  exact ⟨div_pos (pow_pos h.beta _) (by norm_num),hm,pow_pos h.xi _,h.zeta.trans hm,
    by rw [min_eq_right h.zeta,← pow_mul],h.small_power⟩

end Papers.Paper01.Many
