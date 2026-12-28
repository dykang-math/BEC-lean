module

public import Papers.Paper01.Rounds.WeightTail
public import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
  {A : Type*} {T : Finset A} {a : A → ℝ} {U : A → Finset I}
  {J : I → ℝ} {r : ℕ} {q b : ℝ}

open Shared.FiniteWeights

variable [Fintype I]

theorem after_change (D : Network I) (J w : I → ℝ) (p : Bias I) (r : ℕ)
    (x y : I → Bool) (i : I) :
    |after D J w p r x i - after D J w p r y i| ≤ variation D w p x y i := by
  unfold after forecast addChosen
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [abs_mul,abs_of_nonneg (future_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (pow_pos rho_pos _).le)

theorem sum_after_change (D : Network I) (J w : I → ℝ) (p : Bias I) (r : ℕ)
    (S : Finset I) (x y : I → Bool) :
    |(∑ i ∈ S, after D J w p r x i) - ∑ i ∈ S, after D J w p r y i| ≤
      ∑ i ∈ S, variation D w p x y i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun _ _ => after_change ..)

theorem margin_change (D : Network I) (J w : I → ℝ) (p : Bias I) (r : ℕ)
    (S : Finset I) (x y : I → Bool) :
    |margin S (after D J w p r x) - margin S (after D J w p r y)| ≤
      ∑ i ∈ S, variation D w p x y i := by
  unfold margin
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact sum_after_change ..

theorem controlled_sum {F : A → (I → Bool) → ℝ}
    (ha : ∀ j ∈ T, 0 ≤ a j)
    (hf : ∀ j ∈ T, ∀ x y, |F j x - F j y| ≤ ∑ i ∈ U j, variation D w p x y i)
    (hu : ∀ k, incidence T U a k ≤ q^90/b)
    (ht : ∑ i, w i * incidence T U a i ≤ 100) :
    Controlled D w p q b (fun x => ∑ j ∈ T, a j * F j x) := by
  refine ⟨_,?_,fun i => ⟨incidence_nonneg U ha i,hu i⟩,ht⟩
  apply changes_of_terms (f := fun j x => a j * F j x)
  intro j hj x y
  rw [← mul_sub,abs_mul,abs_of_nonneg (ha j hj)]
  exact mul_le_mul_of_nonneg_left (hf j hj x y) (ha j hj)

end Papers.Paper01.Rounds
