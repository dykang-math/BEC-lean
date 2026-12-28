module

public import Papers.Shared.Probability.SubsetTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open Filter Topology

theorem sample_range_root {x : ℝ} (hx : 4 ≤ x)
    (he : x^24 * Real.exp (-x) ≤ 1/192) :
    SampleRange (x^8) (1/(2*x)) := by
  have hp : 0 < x := by linarith only [hx]
  have h₁ : 1 ≤ x := by linarith only [hx]
  refine ⟨one_le_pow₀ h₁,by positivity,?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [momentOrder,show ((1/(2*x))^2)⁻¹ = 4*x^2 by rw [← inv_pow,one_div,inv_inv]; ring]
    have hh : 64 ≤ x^5 := le_trans (by norm_num : (64:ℝ) ≤ 4^5)
      (pow_le_pow_left₀ (by norm_num) hx _)
    apply le_trans (b := 32*x^2)
    · linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*x^2),
        one_le_pow₀ h₁ (n := 2)]
    field_simp
    linarith only [hh]
  rw [show -1/(2*(1/(2*x))) = -x by field_simp]
  linarith only [he]

theorem eventually_sample_range :
    ∀ᶠ d : ℝ in atTop, SampleRange d (1/(2*d^((1:ℝ)/8))) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 24).eventually_le_const
      (by norm_num : (0:ℝ) < 1/192))
  filter_upwards [eventually_ge_atTop ((max 4 a)^8)] with d hd
  have hm : 0 ≤ max 4 a := le_trans (by norm_num) (le_max_left ..)
  have hn := (pow_nonneg hm 8).trans hd
  let x := d^((1:ℝ)/8)
  have hh : x^8 = d := by
    rw [show x = d^((1:ℝ)/8) by rfl,← Real.rpow_mul_natCast hn]
    norm_num
  have hu : max 4 a ≤ x := by
    by_contra! h
    exact (pow_lt_pow_left₀ h (Real.rpow_nonneg hn _) (by decide : 8 ≠ 0)).not_ge
      (hh ▸ hd)
  have hy := sample_range_root ((le_max_left ..).trans hu) (ha x ((le_max_right ..).trans hu))
  rw [hh] at hy
  exact hy

end Papers.Shared.PermutationStats
