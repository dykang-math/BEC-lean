module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Hits

open scoped Classical

variable {I : Type*}

/-- Bound one coefficient by the whole nonnegative generating polynomial. -/
theorem elementary_bound (U : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (l : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a ^ l * (∑ S ∈ U.powersetCard l, ∏ i ∈ S, p i) ≤ Real.exp (a * ∑ i ∈ U, p i) := by
  calc
    _ = ∑ S ∈ U.powersetCard l, ∏ i ∈ S, (a * p i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun S hs => by
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2])
    _ ≤ ∑ S ∈ U.powerset, ∏ i ∈ S, (a * p i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
      exact fun _ _ _ => Finset.prod_nonneg fun i _ => mul_nonneg ha (hp i)
    _ = ∏ i ∈ U, (1 + a * p i) := (Finset.prod_one_add _).symm
    _ ≤ ∏ i ∈ U, Real.exp (a * p i) := by
      apply Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (mul_nonneg ha (hp i)))
      intro i _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := by rw [Finset.mul_sum, Real.exp_sum]

/-- The scaling parameter is fixed before the size and the family are chosen. -/
theorem elementary_power (C : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s)
    (hl : Real.exp ((k:ℝ)+1) * C ≤ Real.log s)
    (U : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hC : ∑ i ∈ U, p i ≤ C)
    {l : ℕ} (hn : Real.log s ≤ (l:ℝ)) :
    ∑ S ∈ U.powersetCard l, ∏ i ∈ S, p i ≤ (s ^ k)⁻¹ := by
  let a := Real.exp ((k:ℝ)+1)
  have ha : 0 < a := Real.exp_pos _
  apply le_of_mul_le_mul_left _ (pow_pos ha l)
  apply (elementary_bound U p hp l ha.le).trans
  have h₁ : a * (∑ i ∈ U, p i) ≤ Real.log s :=
    (mul_le_mul_of_nonneg_left hC ha.le).trans hl
  have h₂ : Real.log s * ((k:ℝ)+1) ≤ (l:ℝ) * ((k:ℝ)+1) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  calc
    _ ≤ Real.exp ((l:ℝ) * ((k:ℝ)+1) + -((k:ℝ) * Real.log s)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hs]

end Papers.Shared.Hits
