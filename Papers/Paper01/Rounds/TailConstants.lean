module

public import Papers.Paper01.Rounds.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

def tailLimit (C : ℝ) := min (1/28) (1/(1568*(C+1)))

variable {q h C : ℝ}

theorem tailLimit_pos (hc : 0 ≤ C) : 0 < tailLimit C := by
  unfold tailLimit
  exact lt_min (by norm_num) (by positivity)

theorem tilt_small (hq : 0 < q) (hu : q ≤ tailLimit C) (hh : 0 < h) :
    h/q^3 * (28 * (q^90/h)) ≤ 1 := by
  have ht : q ≤ 1/28 := hu.trans (min_le_left ..)
  have ha := pow_le_of_le_one hq.le (ht.trans (by norm_num : (1:ℝ)/28 ≤ 1))
    (by decide : (87:ℕ) ≠ 0)
  calc
    _ = 28*q^87 := by field_simp
    _ ≤ 1 := by linarith only [ha, ht]

theorem tilt_exponent (hc : 0 ≤ C) (hq : 0 < q) (hu : q ≤ tailLimit C) (hh : 0 < h) :
    (h/q^3)^2 * (784*C*(q^90/h)) - h/q^3*q^2 ≤ -h/(2*q) := by
  have ht : q ≤ 1/28 := hu.trans (min_le_left ..)
  have ha := pow_le_of_le_one hq.le (ht.trans (by norm_num : (1:ℝ)/28 ≤ 1))
    (by decide : (85:ℕ) ≠ 0)
  have hb := (le_div_iff₀ (by positivity : 0 < 1568*(C+1))).mp
    (hu.trans (min_le_right ..))
  have hd : 1568*C*q^85 ≤ 1 := by
    linarith only [hq,hb,mul_le_mul_of_nonneg_left ha hc]
  calc
    _ = (1568*C*q^85 - 2)*(h/(2*q)) := by field_simp; ring
    _ ≤ (-1)*(h/(2*q)) := mul_le_mul_of_nonneg_right (by linarith only [hd]) (by positivity)
    _ = _ := by rw [neg_one_mul,neg_div]

end Papers.Paper01.Rounds
