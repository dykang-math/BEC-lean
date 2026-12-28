module

public import Papers.Paper01.Parameters
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Filter Topology

theorem fifth_root_tendsto : Tendsto (fun x : ℝ => x ^ ((1:ℝ)/5)) atTop atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  let b := max 0 a
  have hb : 0 ≤ b := le_max_left _ _
  filter_upwards [eventually_ge_atTop (b^5)] with x hx
  have hh := Real.rpow_le_rpow (pow_nonneg hb 5) hx (by norm_num : 0 ≤ (1:ℝ)/5)
  rw [← Real.rpow_natCast_mul hb] at hh
  norm_num at hh
  exact (le_max_right 0 a).trans hh

theorem epsilon_tendsto : Tendsto structuralEpsilon atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (fifth_root_tendsto.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem epsilon_threshold {a : ℝ} (ha : 0 < a) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k, k₀ ≤ k → structuralEpsilon k ≤ a := by
  obtain ⟨k,h⟩ := eventually_atTop.mp (epsilon_tendsto.eventually_le_const ha)
  exact ⟨k+1,Nat.succ_pos _,fun n hn => h n (Nat.le_of_succ_le hn)⟩

end Papers.Paper01.Parts
