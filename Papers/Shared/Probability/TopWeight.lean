module

public import Papers.Shared.Probability.EqualMixture
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
variable {I : Type*} [Fintype I] {h : ℕ} {c w : I → ℝ}

/-- A fractional selection of total weight at most h is no better
than the sum of the h largest nonnegative entries. -/
theorem top_weight (hh : 0 < h) (hle : h ≤ Fintype.card I)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ht : ∑ i, w i ≤ (h : ℝ)) :
    ∃ E : Finset I, E.card = h ∧ ∑ i, w i * c i ≤ ∑ i ∈ E, c i := by
  obtain ⟨E,hE,a,ha,hb⟩ := top_level hh (hle.trans_eq Finset.card_univ.symm) c
  have hcard := (Finset.mem_powersetCard.mp hE).2
  refine ⟨E,hcard,?_⟩
  by_cases hn : 0 ≤ a
  · have hl : (∑ i, w i*(c i-a)) ≤ ∑ i ∈ E, (c i - a) := by
      rw [← Finset.sum_add_sum_compl E]
      apply add_le_of_le_of_nonpos
      · exact Finset.sum_le_sum (fun i hi => mul_le_of_le_one_left
          (sub_nonneg.mpr (ha i hi)) (hw i).2)
      exact Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i).1
        (sub_nonpos.mpr (hb i (Finset.mem_univ _) (Finset.mem_compl.mp hi))))
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      Finset.sum_const,nsmul_eq_mul,hcard] at hl
    linarith only [hl,mul_le_mul_of_nonneg_right ht hn]
  rw [← Finset.sum_add_sum_compl E]
  apply add_le_of_le_of_nonpos
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hc i) (hw i).2
  exact Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i).1
    ((hb i (Finset.mem_univ _) (Finset.mem_compl.mp hi)).trans (le_of_not_ge hn)))

end Papers.Shared.Draws
