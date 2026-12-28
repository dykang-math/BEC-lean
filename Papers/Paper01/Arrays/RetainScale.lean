module

public import Papers.Paper01.Arrays.Schedule
public import Papers.Paper01.Arrays.SwitchThreshold
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds

variable {ζ ζ' q s : ℝ}

/-- Separate the small linear and bilinear error budgets. -/
structure RetainScale (ζ ζ' q : ℝ) : Prop where
  row : q ≤ ζ^5 ∧ ζ^5 ≤ θ^2/16 * ζ
  col : q ≤ ζ'^5 ∧ ζ'^5 ≤ θ^2/16 * ζ'
  middle : q ≤ ζ*ζ'/1000000

theorem retain_scale (hg : GraphParameters s ζ ζ' q) (hl : 16 ≤ Real.log s) :
    RetainScale ζ ζ' q := by
  have he := (zeta_bounds hg hl).1
  have hz : max ζ ζ' ≤ 1/100 := he.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num)
      ((by norm_num : (100:ℝ) ≤ 16^2).trans (pow_le_pow_left₀ (by norm_num) hl 2)))
  have hm := lt_min hg.1 hg.2.2.1
  have ha {z : ℝ} (hz₀ : min ζ ζ' ≤ z) (hz₁ : z ≤ max ζ ζ') :
      q ≤ z^5 ∧ z^5 ≤ θ^2/16 * z := by
    refine ⟨hg.2.2.2.2.1.le.trans (pow_le_pow_left₀ hm.le hz₀ _),?_⟩
    rw [show (5:ℕ) = 4+1 from rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (hm.le.trans hz₀) (hz₁.trans hz) 4).trans (by norm_num [θ]))
      (hm.le.trans hz₀)
  refine ⟨ha (min_le_left ..) (le_max_left ..),ha (min_le_right ..) (le_max_right ..),?_⟩
  have hx := (min_le_left ζ ζ').trans ((le_max_left ..).trans hz)
  rw [hg.2.2.2.2.1,show (5:ℕ) = 2+3 from rfl,pow_add,sq]
  apply (mul_le_mul (mul_le_mul (min_le_left ..) (min_le_right ..) hm.le hg.1.le)
    (pow_le_pow_left₀ hm.le hx 3) (pow_nonneg hm.le _) (mul_nonneg hg.1.le hg.2.2.1.le)).trans_eq
  ring

end Papers.Paper01.Arrays
