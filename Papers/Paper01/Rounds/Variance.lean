module

public import Papers.Paper01.Rounds.ExposeChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
     {Φ : (I → Bool) → ℝ} {f : I → ℝ}
     {B C : ℝ}

omit [LinearOrder I] in
theorem Load.sensitivity_nonneg (h : Load D w) (hf : ∀ i, 0 ≤ f i) :
    ∀ i, 0 ≤ sensitivity D w f i :=
  h.boost_nonneg (by norm_num) (h.boost_nonneg (by norm_num) hf)

omit [LinearOrder I] in
theorem Load.sensitivity_le (h : Load D w) (hB : 0 ≤ B) (hf : ∀ i, f i ≤ B) (i : I) :
    sensitivity D w f i ≤ 28 * B := by
  apply (h.boost_le (c := 1) (by norm_num) (B := (1+2*3)*B)
    (mul_nonneg (by norm_num) hB) (h.boost_le (by norm_num) hB hf) i).trans
  exact le_of_eq (by ring)

variable [Fintype I]

theorem Round.sensitivity_total (h : Round D w p) (hf : ∀ i, 0 ≤ f i)
    (ht : ∑ i, w i * f i ≤ C) :
    (∑ i, p.prob i * sensitivity D w f i) ≤ 28 * C := by
  have hg := h.toLoad.boost_nonneg (c := 2) (by norm_num) hf
  apply le_trans (b := ∑ i, w i * sensitivity D w f i)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h.le_weight i) (h.toLoad.sensitivity_nonneg hf i)
  have h₁ := h.toLoad.boost_total (c := 2) (by norm_num) hf
  have h₂ := h.toLoad.boost_total (c := 1) (by norm_num) hg
  unfold sensitivity
  linarith only [ht,h₁,h₂]

theorem Round.variance_bound (h : Round D w p) (hB : 0 ≤ B) (hf : ∀ i, 0 ≤ f i)
    (hu : ∀ i, f i ≤ B) (ht : ∑ i, w i * f i ≤ C) :
    (∑ i, p.prob i * sensitivity D w f i ^ 2) ≤ 784 * C * B := by
  let v := sensitivity D w f
  calc
    _ ≤ (∑ i, p.prob i * v i) * (28 * B) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.toLoad.sensitivity_le hB hu i)
        (mul_nonneg (p.nonneg i) (h.toLoad.sensitivity_nonneg hf i))
    _ ≤ (28 * C) * (28 * B) := mul_le_mul_of_nonneg_right
      (h.sensitivity_total hf ht) (mul_nonneg (by norm_num) hB)
    _ = _ := by ring

end Papers.Paper01.Rounds
