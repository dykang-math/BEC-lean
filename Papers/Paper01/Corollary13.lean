module

public import Papers.Paper01.LargeDegreeBEC
public import Papers.Paper01.ThresholdArithmetic

@[expose] public section

namespace Papers.Paper01

open Filter
open scoped Topology

variable {D : ℕ} {ε : ℝ}

theorem good_max_of_largeDegreeBECAt (h : LargeDegreeBECAt D)
    (hε : 0 < ε) (hh : ε ≤ 1 / 2) : Good ε (max (thresholdR ε) D) := by
  intro n V W _ _ hV hW H F _ _ hd hprod
  obtain ⟨hr, hD⟩ := max_le_iff.mp hd
  apply h n V W hV hW H F hD
  rw [bec_product_eq]
  exact bec_of_thresholdR_le hε hh hr min_le_max hprod

theorem exists_good_of_largeDegreeBEC (h : LargeDegreeBEC) (hε : 0 < ε) (hu : ε < 1) :
    ∃ k, Good ε k := by
  rcases le_or_gt ε (1 / 2) with hh | hh
  · obtain ⟨D, hD⟩ := h
    exact ⟨_, good_max_of_largeDegreeBECAt hD hε hh⟩
  · exact ⟨0, good_zero_of_half_lt ⟨hh, hu⟩⟩

theorem isPackingThreshold_of_largeDegreeBEC (h : LargeDegreeBEC)
    (hε : 0 < ε) (hu : ε < 1) : IsPackingThreshold ε (d₀ ε) :=
  (isPackingThreshold_iff_exists ε).mpr (exists_good_of_largeDegreeBEC h hε hu)

theorem bounds_of_largeDegreeBECAt (h : LargeDegreeBECAt D)
    (hε : 0 < ε) (hh : ε ≤ 1 / 2) :
    thresholdR ε ≤ d₀ ε ∧ d₀ ε ≤ max (thresholdR ε) D := by
  have hleast := isPackingThreshold_of_largeDegreeBEC ⟨D, h⟩ hε
    (hh.trans_lt (by norm_num))
  exact ⟨thresholdR_le_of_good hε hh _ hleast.1,
    hleast.2 (good_max_of_largeDegreeBECAt h hε hh)⟩

/-- Each witness of MainAt gives the bound with that same witness. -/
theorem thresholdBounds_of_mainAt {n₀ : ℕ} (h : MainAt n₀) : ThresholdBounds n₀ :=
  fun _ hε hh => bounds_of_largeDegreeBECAt (largeDegreeBECAt_of_mainAt h) hε hh

theorem eventually_threshold_eq_of_largeDegreeBEC (h : LargeDegreeBEC) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), d₀ ε = thresholdR ε := by
  obtain ⟨D, hD⟩ := h
  filter_upwards [eventually_threshold_range, tendsto_thresholdR.eventually (eventually_ge_atTop D)]
    with ε hε hr
  obtain ⟨hl, hu⟩ := bounds_of_largeDegreeBECAt hD hε.1 hε.2
  rw [max_eq_left hr] at hu
  exact le_antisymm hu hl

theorem threshold_isBigO_of_largeDegreeBEC (h : LargeDegreeBEC) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (d₀ ε : ℝ) - 2 / ε) (fun _ => (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, ?_⟩
  filter_upwards [eventually_threshold_range, eventually_threshold_eq_of_largeDegreeBEC h]
    with ε hε heq
  obtain ⟨hp, hu⟩ := thresholdR_error hε.1 hε.2
  rw [heq, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hp, norm_one, mul_one]
  exact hu.le

theorem corollary13_of_largeDegreeBEC (h : LargeDegreeBEC) : Corollary13 :=
  ⟨fun _ hε hu => isPackingThreshold_of_largeDegreeBEC h hε hu,
   fun _ hh hu => (threshold_of_half_lt hh hu).2,
   fun _ _ hmain => thresholdBounds_of_mainAt hmain,
   eventually_threshold_eq_of_largeDegreeBEC h,
   threshold_isBigO_of_largeDegreeBEC h⟩

theorem corollary13_of_theorem11 (h : Theorem11) : Corollary13 :=
  corollary13_of_largeDegreeBEC (largeDegreeBEC_of_theorem11 h)

end Papers.Paper01
