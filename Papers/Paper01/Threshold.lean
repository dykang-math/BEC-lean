module

public import Papers.Paper01.Basic
public import Papers.Shared.GraphTheory.SauerSpencer
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

theorem thresholdX_pos {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) :
    0 < thresholdX ε := by
  have ht : (1 - 2 * ε) / (1 - ε) < 1 := by
    apply (div_lt_one (by linarith : 0 < 1 - ε)).mpr
    linarith
  exact div_pos zero_lt_one (sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht)))

theorem good_zero_of_half_lt {ε : ℝ} (hε : ε ∈ Set.Ioo (1 / 2 : ℝ) 1) : Good ε 0 := by
  intro n V W _ _ hV hW H F _ _ _ hprod
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact packs_of_card_zero (hV.trans hn) (hW.trans hn)
  apply sauer_spencer H F (hV.trans hW.symm)
  rw [hV, mul_assoc, ← min_mul_max H.maxDegree F.maxDegree]
  have hstrict : (1 - ε) * (n : ℝ) < 1 / 2 * n :=
    mul_lt_mul_of_pos_right (by linarith [hε.1]) (Nat.cast_pos.mpr hn)
  have h : 2 * ((d H F : ℝ) * b H F) < n := by linarith
  change 2 * (d H F * b H F) < n
  exact_mod_cast h

theorem threshold_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) (hupper : ε < 1) :
    IsPackingThreshold ε (d₀ ε) ∧ d₀ ε = 0 := by
  have h := good_zero_of_half_lt ⟨hε, hupper⟩
  have hmin := (isPackingThreshold_iff_exists ε).mpr ⟨0, h⟩
  exact ⟨hmin, Nat.le_zero.mp (hmin.2 h)⟩

end Papers.Paper01
