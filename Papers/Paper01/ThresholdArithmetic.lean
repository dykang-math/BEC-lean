module

public import Papers.Paper01.Threshold
public import Papers.Paper01.CliqueExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Papers.Paper01

variable {ε : ℝ}

theorem thresholdX_denom_pos (hε : 0 < ε) (hh : ε ≤ 1 / 2) :
    0 < 1 - Real.sqrt ((1 - 2 * ε) / (1 - ε)) :=
  one_div_pos.mp (thresholdX_pos hε hh)

theorem one_le_thresholdX (hε : 0 < ε) (hh : ε ≤ 1 / 2) : 1 ≤ thresholdX ε := by
  apply (le_div_iff₀ (thresholdX_denom_pos hε hh)).mpr
  rw [one_mul]
  exact sub_le_self _ (Real.sqrt_nonneg _)

theorem two_le_thresholdR (hε : 0 < ε) (hh : ε ≤ 1 / 2) : 2 ≤ thresholdR ε :=
  Nat.succ_le_succ (Nat.le_floor (by simpa using one_le_thresholdX hε hh))

theorem thresholdX_lt_thresholdR (ε : ℝ) : thresholdX ε < (thresholdR ε : ℝ) := by
  simpa only [thresholdR, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (thresholdX ε)

theorem thresholdR_of_thresholdX_eq_nat {m : ℕ} (hx : thresholdX ε = m) :
    thresholdR ε = m + 1 := by
  rw [thresholdR, hx, Nat.floor_natCast]

theorem threshold_half : thresholdX (1 / 2) = 1 ∧ thresholdR (1 / 2) = 2 := by
  have h : thresholdX (1 / 2) = 1 := by norm_num [thresholdX]
  exact ⟨h, thresholdR_of_thresholdX_eq_nat (m := 1) (by simpa using h)⟩

theorem threshold_three_sevenths :
    thresholdX (3 / 7) = 2 ∧ thresholdR (3 / 7) = 3 := by
  have hs : Real.sqrt ((1 - 2 * (3 / 7)) / (1 - 3 / 7)) = 1 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have h : thresholdX (3 / 7) = 2 := by
    rw [thresholdX, hs]
    norm_num
  exact ⟨h, thresholdR_of_thresholdX_eq_nat (m := 2) (by simpa using h)⟩

/-- Write the slack as a difference of squares before taking square roots. -/
theorem threshold_difference (hh : ε ≤ 1 / 2) (a : ℝ) :
    a ^ 2 - (1 - ε) * (a ^ 2 + 2 * a - 1) =
      (1 - ε) * (a - 1) ^ 2 -
        (1 - ε) * (a * Real.sqrt ((1 - 2 * ε) / (1 - ε))) ^ 2 := by
  have hp : 0 < 1 - ε := by linarith
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hp.le)]
  field_simp
  ring

theorem quadratic_iff_le_thresholdX (hε : 0 < ε) (hh : ε ≤ 1 / 2)
    {a : ℝ} (ha : 1 ≤ a) :
    a ^ 2 ≤ (1 - ε) * (a ^ 2 + 2 * a - 1) ↔ a ≤ thresholdX ε := by
  have hp : 0 < 1 - ε := by linarith
  rw [← sub_nonpos, threshold_difference hh, sub_nonpos, mul_le_mul_iff_right₀ hp,
    sq_le_sq₀ (sub_nonneg.mpr ha) (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
    thresholdX, le_div_iff₀ (thresholdX_denom_pos hε hh)]
  constructor <;> intro h <;> linarith

theorem thresholdX_quadratic (hε : 0 < ε) (hh : ε ≤ 1 / 2) :
    thresholdX ε ^ 2 = (1 - ε) * (thresholdX ε ^ 2 + 2 * thresholdX ε - 1) := by
  have hx := (eq_div_iff (thresholdX_denom_pos hε hh).ne').mp
    (show thresholdX ε = 1 / (1 - Real.sqrt ((1 - 2 * ε) / (1 - ε))) from rfl)
  have he : thresholdX ε - 1 = thresholdX ε * Real.sqrt ((1 - 2 * ε) / (1 - ε)) := by
    linarith
  rw [← sub_eq_zero, threshold_difference hh, he, sub_self]

/-- The denominator-free comparison in Section 11.1. -/
theorem threshold_polynomial (a c : ℝ) :
    a * c * (a ^ 2 + 2 * a - 1) - a ^ 2 * (a * c + a + c - 1) =
      a * (c - a) * (a - 1) := by
  ring

theorem quadratic_of_bec_failure {d b n : ℕ} (hd : 1 ≤ d) (hdb : d ≤ b)
    (hh : ε ≤ 1 / 2) (hprod : (d : ℝ) * b ≤ (1 - ε) * n)
    (hbad : n + 1 < (d + 1) * (b + 1)) :
    (d : ℝ) ^ 2 ≤ (1 - ε) * ((d : ℝ) ^ 2 + 2 * d - 1) := by
  have hn : n + 1 ≤ d * b + d + b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hbad
    omega
  have hn' : (n : ℝ) + 1 ≤ (d : ℝ) * b + d + b := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdb' : (d : ℝ) ≤ b := by exact_mod_cast hdb
  have hp : 0 < (d : ℝ) * b := mul_pos (by linarith) (by linarith)
  have hc : (d : ℝ) ^ 2 * n ≤ d * (b : ℝ) * ((d : ℝ) ^ 2 + 2 * d - 1) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show (n : ℝ) ≤ d * (b : ℝ) + d + b - 1 by linarith) (sq_nonneg _))
    rw [← sub_nonneg, threshold_polynomial]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hdb'))
      (sub_nonneg.mpr hd')
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ ((1 - ε) * n) * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    _ = (1 - ε) * ((d : ℝ) ^ 2 * n) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 - ε by linarith)).trans_eq (by ring)

theorem bec_of_thresholdR_le {d b n : ℕ} (hε : 0 < ε) (hh : ε ≤ 1 / 2)
    (hd : thresholdR ε ≤ d) (hdb : d ≤ b) (hprod : (d : ℝ) * b ≤ (1 - ε) * n) :
    (d + 1) * (b + 1) ≤ n + 1 := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) ((two_le_thresholdR hε hh).trans hd)
  by_contra! hbad
  have h := (quadratic_iff_le_thresholdX hε hh (Nat.one_le_cast.mpr hd1)).mp
    (quadratic_of_bec_failure hd1 hdb hh hprod hbad)
  exact (thresholdX_lt_thresholdR ε).not_ge (h.trans' (Nat.cast_le.mpr hd))

open CliqueExample in
theorem thresholdR_le_of_good (hε : 0 < ε) (hh : ε ≤ 1 / 2) (k : ℕ)
    (hk : Good ε k) : thresholdR ε ≤ k := by
  let m := ⌊thresholdX ε⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa using one_le_thresholdX hε hh)
  have hq := (quadratic_iff_le_thresholdX hε hh (Nat.one_le_cast.mpr hm)).mpr
    (Nat.floor_le (thresholdX_pos hε hh).le)
  have hc : (Fintype.card (Vertex m m) : ℝ) + 2 = ((m : ℝ) + 1) * (m + 1) := by
    exact_mod_cast card_add_two hm m
  have hn : (Fintype.card (Vertex m m) : ℝ) = (m : ℝ) ^ 2 + 2 * m - 1 := by
    linarith
  change m + 1 ≤ k
  by_contra! hsmall
  apply not_packs hm le_rfl
  apply hk (Fintype.card (Vertex m m)) _ _ rfl rfl
  · simpa [d, maxDegree m hm] using (Nat.le_of_lt_succ hsmall)
  · simpa only [d, b, maxDegree m hm, min_self, max_self, hn, sq] using hq

theorem thresholdX_identity (hε : 0 < ε) (hh : ε ≤ 1 / 2) :
    2 / ε = thresholdX ε + 5 / 2 + 1 / (4 * thresholdX ε - 2) := by
  have hp : 0 < 4 * thresholdX ε - 2 := by linarith [one_le_thresholdX hε hh]
  rw [div_eq_iff hε.ne']
  apply mul_right_cancel₀ hp.ne'
  rw [mul_right_comm _ ε, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [thresholdX_quadratic hε hh]

theorem thresholdR_error (hε : 0 < ε) (hh : ε ≤ 1 / 2) :
    0 < 2 / ε - thresholdR ε ∧ 2 / ε - thresholdR ε < 3 := by
  have hx := one_le_thresholdX hε hh
  have hp : 0 < 4 * thresholdX ε - 2 := by linarith
  have hu : 1 / (4 * thresholdX ε - 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr : (thresholdR ε : ℝ) ≤ thresholdX ε + 1 := by
    rw [thresholdR, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (thresholdX_pos hε hh).le) _
  rw [thresholdX_identity hε hh]
  constructor
  · linarith [one_div_pos.mpr hp]
  · linarith [thresholdX_lt_thresholdR ε]

open Filter
open scoped Topology

theorem eventually_threshold_range :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 / 2 := by
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact hp.and ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
    nhdsWithin_le_nhds |>.mono fun _ h => h.le)

theorem tendsto_thresholdR : Tendsto thresholdR (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro N
  have hp : 0 < (N : ℝ) + 3 := by positivity
  have he := eventually_lt_nhds (show 0 < 2 / ((N : ℝ) + 3) by positivity)
  filter_upwards [eventually_threshold_range, he.filter_mono nhdsWithin_le_nhds] with ε h hsmall
  have hlarge : (N : ℝ) + 3 < 2 / ε := by
    rw [lt_div_iff₀ h.1, mul_comm]
    exact (lt_div_iff₀ hp).mp hsmall
  exact Nat.cast_le.mp (show (N : ℝ) ≤ thresholdR ε by linarith [(thresholdR_error h.1 h.2).2])

end Papers.Paper01
