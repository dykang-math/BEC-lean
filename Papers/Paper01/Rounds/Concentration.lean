module

public import Papers.Paper01.Rounds.TailConstants

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
     {Φ : (I → Bool) → ℝ} {f : I → ℝ}

theorem Changes.tail [Fintype I] {C q h : ℝ} (hc : Changes D w p Φ f)
    (hr : Round D w p) (hC : 0 ≤ C) (hq : 0 < q) (hu : q ≤ tailLimit C) (hh : 0 < h)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ q^90/h) (ht : ∑ i, w i * f i ≤ C) :
    p.law.real {x | q^2 < |Φ x - p.avg Φ|} ≤ 2 * Real.exp (-h/(2*q)) := by
  have hlo := fun i => (hf i).1
  have hhi := fun i => (hf i).2
  have hB : 0 ≤ q^90/h := by positivity
  have hz : 0 ≤ h/q^3 := by positivity
  have hv (i : I) : h/q^3 * sensitivity D w f i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hr.toLoad.sensitivity_le hB hhi i) hz).trans
      (tilt_small hq hu hh)
  have hb := (hc.differences hr hlo).tail hz hv (q^2)
  rw [p.live_avg,p.live_real (fun x => q^2 < |Φ x - p.avg Φ|)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((sub_le_sub (mul_le_mul_of_nonneg_left (hr.variance_bound hB hlo hhi ht) (sq_nonneg _)) le_rfl).trans
      (tilt_exponent hC hq hu hh))) (by norm_num))

end Papers.Paper01.Rounds
