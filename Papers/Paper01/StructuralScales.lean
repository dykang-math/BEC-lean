module

public import Papers.Paper01.Parts.SmallEpsilon
public import Papers.Paper01.ParameterBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Scales

open scoped Classical
open Filter Topology

/-- Work in the variable r = (log k)^(1/5) to keep the hierarchy
of exponents integral. -/
def root (k : ℕ) : ℝ := Real.log (k:ℝ) ^ ((1:ℝ)/5)
def decay (i k : ℕ) : ℝ := Real.exp (-(root k)^i)

theorem tendsto_root : Tendsto root atTop atTop :=
  Parts.fifth_root_tendsto.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem decay_pos (i k : ℕ) : 0 < decay i k := Real.exp_pos _

theorem decay_le {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : decay i k ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (Real.rpow_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr hk)) _) _))

theorem root_power {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    root k ^ i = Real.log (k:ℝ) ^ ((i:ℝ)/5) := by
  rw [root,← Real.rpow_mul_natCast (Real.log_nonneg (Nat.one_le_cast.mpr hk))]
  congr 1
  ring

theorem root_fifth {k : ℕ} (hk : 1 ≤ k) : root k ^ 5 = Real.log (k:ℝ) := by
  rw [root_power hk]
  norm_num

theorem decay_one (k : ℕ) : decay 1 k = structuralEpsilon k := by
  rw [decay,pow_one]; rfl

theorem decay_two {k : ℕ} (hk : 1 ≤ k) : decay 2 k = psi k := by
  rw [decay,root_power hk]
  norm_num [psi]

theorem nat_rpow {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (k:ℝ)^(-c) = Real.exp (-c * root k^5) := by
  rw [root_fifth hk,Real.rpow_def_of_pos (Nat.cast_pos.mpr hk),mul_comm]

/-- The faster exponential eventually absorbs every fixed power and
constant multiple of the slower one. -/
theorem separate {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (c : ℝ) : ∀ᶠ k : ℕ in atTop, Real.exp (-b*root k^j) ≤ a*(decay i k)^c := by
  filter_upwards [tendsto_root.eventually (eventually_ge_atTop 1),
    tendsto_root.eventually (eventually_ge_atTop (-Real.log a)),
    tendsto_root.eventually (eventually_ge_atTop ((c+1)/b))] with k hk h₁ h₂
  have hm := pow_le_pow_right₀ hk hi
  rw [pow_one] at hm
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp h₂)
    (pow_nonneg (zero_le_one.trans hk) i)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hj) hb.le
  rw [pow_succ] at hu
  rw [decay,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_log ha,
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [ht,hu,hm,h₁]

theorem separate_nat {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) {a : ℝ} (ha : 0 < a)
    (m : ℕ) : ∀ᶠ k : ℕ in atTop, decay j k ≤ a*(decay i k)^m := by
  filter_upwards [separate hi hj zero_lt_one ha m] with k hk
  simpa only [Real.rpow_natCast,neg_one_mul,decay] using hk

theorem large_product {i : ℕ} (hi : 1 ≤ i) (hi' : i < 5) (m : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, a ≤ (decay i k)^m * k := by
  filter_upwards [separate_nat hi hi' (inv_pos.mpr ha) m,eventually_ge_atTop 1] with k h hk
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [decay,root_fifth hk,Real.exp_neg,Real.exp_log hp,← one_div,
      ← div_eq_inv_mul,div_le_div_iff₀ hp ha,one_mul] at h
  exact h

end Papers.Paper01.Scales
