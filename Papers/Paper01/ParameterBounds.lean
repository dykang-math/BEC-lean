module

public import Papers.Paper01.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.Paper01

open Filter

theorem delta_eq_exp {k : ℕ} (hk : 1 ≤ k) :
    delta k = Real.exp (-(Real.log (k : ℝ) / 100000)) := by
  rw [delta, Real.rpow_def_of_pos (Nat.cast_pos.mpr hk)]
  congr 1
  ring

theorem delta_le_half_of_log {k : ℕ} (hk : 1 ≤ k) (hl : 100000 ≤ Real.log (k : ℝ)) :
    delta k ≤ 1 / 2 := by
  rw [delta_eq_exp hk, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h : Real.log 2 ≤ Real.log (k : ℝ) / 100000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr h

theorem log_succ_le_twice_log {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
  have h : k + 1 ≤ k ^ 2 := by nlinarith
  have ht := Real.log_le_log (by positivity : 0 < ((k + 1 : ℕ) : ℝ))
    (show ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 by exact_mod_cast h)
  rw [Real.log_pow] at ht
  norm_num at ht
  simpa only [Nat.cast_add, Nat.cast_one] using ht

/-- A sufficient bound on the logarithm, without evaluating its exponential. -/
theorem eight_mul_rpow_le_div {L : ℝ} (hL : (1600000 : ℝ) ^ 2 ≤ L) :
    8 * L ^ ((2 : ℝ) / 5) ≤ L / 200000 := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 ≤ L := zero_le_one.trans h1
  have hr : L ^ ((2 : ℝ) / 5) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hs := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1600000) h0).mpr hL
  have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg L)
  rw [← sq, Real.sq_sqrt h0] at hm
  linarith only [hr, hm]

theorem delta_le_psi_pow_of_log {k : ℕ} (hk : 2 ≤ k)
    (hL : (1600000 : ℝ) ^ 2 ≤ Real.log ((k + 1 : ℕ) : ℝ)) :
    delta k ≤ psi (k + 1) ^ 8 := by
  rw [delta_eq_exp (by omega : 1 ≤ k), psi, ← Real.exp_nat_mul, Real.exp_le_exp,
    show ((8 : ℕ) : ℝ) = 8 by norm_num]
  linarith only [eight_mul_rpow_le_div hL, log_succ_le_twice_log hk]

theorem eventually_parameter_bounds :
    ∀ᶠ k : ℕ in atTop, delta k ≤ 1 / 2 ∧ delta k ≤ psi (k + 1) ^ 8 := by
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop ((1600000 : ℝ) ^ 2))] with k hk hL
  change (1600000 : ℝ) ^ 2 ≤ Real.log (k : ℝ) at hL
  have hk' : 1 ≤ k := by omega
  exact ⟨delta_le_half_of_log hk' (by linarith only [hL]),
    delta_le_psi_pow_of_log hk
      (hL.trans (Real.log_le_log (Nat.cast_pos.mpr hk') (Nat.cast_le.mpr (Nat.le_succ k))))⟩

theorem exists_parameter_threshold :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, delta k ≤ 1 / 2 ∧ delta k ≤ psi (k + 1) ^ 8 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp eventually_parameter_bounds
  exact ⟨max 1 K, Nat.zero_lt_one.trans_le (le_max_left _ _),
    fun k hk => hK k ((le_max_right _ _).trans hk)⟩

theorem delta_sq_lt_three_psi_pow {k : ℕ} (hk : 1 ≤ k) (hp : delta k ≤ psi (k + 1) ^ 8) :
    delta k ^ 2 < 3 * psi (k + 1) ^ 8 := by
  apply lt_of_le_of_lt ((delta_sq_le hk).trans hp)
  linarith only [pow_pos (psi_pos (k + 1)) 8]

end Papers.Paper01
