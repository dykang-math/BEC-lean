module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace Papers.Shared.FiniteWeights

open scoped Classical

variable {A I : Type*} [DecidableEq I]

def incident (S : Finset A) (U : A → Finset I) (i : I) := S.filter (i ∈ U ·)

def incidence (S : Finset A) (U : A → Finset I) (a : A → ℝ) (i : I) :=
  ∑ j ∈ incident S U i, a j

theorem incidence_nonneg {S : Finset A} (U : A → Finset I) {a : A → ℝ}
    (h : ∀ j ∈ S, 0 ≤ a j) (i : I) : 0 ≤ incidence S U a i :=
  Finset.sum_nonneg fun j hj => h j (Finset.mem_filter.mp hj).1

theorem incidence_dot [Fintype I] (S : Finset A) (U : A → Finset I)
    (a : A → ℝ) (b : I → ℝ) :
    (∑ j ∈ S, a j * ∑ i ∈ U j, b i) = ∑ i, incidence S U a i * b i := by
  have he (j : A) : (∑ i ∈ U j, b i) = ∑ i, if i ∈ U j then b i else 0 := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  simp only [incidence,incident,he,Finset.sum_filter,Finset.mul_sum,Finset.sum_mul,
    ite_mul,mul_ite,zero_mul,mul_zero]
  rw [Finset.sum_comm]

theorem incidence_total [Fintype I] {S : Finset A} {U : A → Finset I} {a : A → ℝ}
    {w : I → ℝ} {c : ℝ} (ha : ∀ j ∈ S, 0 ≤ a j)
    (hb : ∀ j ∈ S, ∑ i ∈ U j, w i ≤ c) :
    (∑ i, w i * incidence S U a i) ≤ c * ∑ j ∈ S, a j := by
  simp only [mul_comm (w _) (incidence ..),← incidence_dot]
  rw [mul_comm c,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (ha j hj)

end Papers.Shared.FiniteWeights
