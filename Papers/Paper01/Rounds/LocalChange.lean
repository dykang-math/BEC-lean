module

public import Papers.Paper01.Rounds.Trimming
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
  {R : I → Finset I} {q : ℝ}

open Shared.FiniteWeights

variable [Fintype I]

def variation (D : Network I) (w : I → ℝ) (p : Bias I) (x y : I → Bool) (i : I) :=
  difference D x y i + |renew D w p x i - renew D w p y i|

theorem variation_nonneg (D : Network I) (w : I → ℝ) (p : Bias I)
    (x y : I → Bool) (i : I) : 0 ≤ variation D w p x y i :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Charge a sum of local changes to the entries on which they depend. -/
theorem changes_of_terms {A : Type*} {T : Finset A} {f : A → (I → Bool) → ℝ}
    {a : A → ℝ} {U : A → Finset I}
    (hf : ∀ j ∈ T, ∀ x y, |f j x - f j y| ≤ a j * ∑ i ∈ U j, variation D w p x y i) :
    Changes D w p (fun x => ∑ j ∈ T, f j x) (incidence T U a) := by
  intro x y _ _
  change |(∑ j ∈ T, f j x) - ∑ j ∈ T, f j y| ≤
    ∑ i, incidence T U a i * variation D w p x y i
  rw [← Finset.sum_sub_distrib,← incidence_dot]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj => hf j hj x y)

theorem Trim.change (ht : Trim D w S R q) (h : Round D w p) :
    Changes D w p (proxy D w p S R) (incidence S R (fun i => 2*w i)) := by
  apply changes_of_terms (f := fun i x => majorant D w p R x i)
  intro i hi x y
  have hs := h.stay_sub (ht.sub i hi)
  have hn := h.stay_sub_pos (ht.sub i hi)
  have hu : w i / stay D p (R i) ≤ 2 * w i := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hs (h.nonneg i)]
  unfold majorant
  rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg (h.nonneg i) hn.le)]
  apply mul_le_mul hu _ (abs_nonneg _) (mul_nonneg (by norm_num) (h.nonneg i))
  exact (quiet_change D (R i) x y).trans (Finset.sum_le_sum fun j _ =>
    le_add_of_nonneg_right (abs_nonneg _))

theorem Trim.charge (ht : Trim D w S R q) (h : Round D w p) :
    ∑ k, w k * incidence S R (fun i => 2*w i) k ≤ 6 * ∑ i ∈ S, w i := by
  have hu (i : I) (hi : i ∈ S) : ∑ k ∈ R i, w k ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (ht.sub i hi)
      (fun k _ _ => h.nonneg k)).trans (h.total i)
  apply le_trans (incidence_total
    (fun i _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.nonneg i)) hu)
  rw [← Finset.mul_sum]
  linarith

end Papers.Paper01.Rounds
