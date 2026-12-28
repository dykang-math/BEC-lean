module

public import Papers.Paper01.PermutationMoments
public import Papers.Shared.Probability.PrescriptionSwap
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.MomentExamples

open Papers.Shared.PermutationStats MeasureTheory
open scoped Classical

theorem half_order : momentOrder (1 / 2) = 4 := by
  unfold momentOrder
  norm_num

theorem integral_inverse_square {η : ℝ} {n : ℕ} (h : (η ^ 2)⁻¹ = (n : ℝ)) :
    momentOrder η = n := by
  rw [momentOrder, h, Nat.ceil_natCast]

variable {P V : Type*} [Fintype P] [Fintype V]

theorem zeroth_moment (X : (P ≃ V) → ℝ) (S : Finset P) (τ : P ≃ V) :
    mean (prescription S τ) (fun σ => X σ ^ 0) = 1 := by
  rw [mean_eq_expect (prescription_nonempty S τ)]
  simp only [pow_zero, Finset.expect_const (prescription_nonempty S τ)]

theorem full_information (X : (P ≃ V) → ℝ) (τ : P ≃ V) :
    mean (prescription Finset.univ τ) X = X τ := by
  rw [mean_eq_sum_div (prescription_nonempty _ _), prescription_univ]
  simp

theorem empty_information (τ : P ≃ V) :
    given (prescription ∅ τ) = Papers.Shared.Listed.law (P ≃ V) := by
  let : MeasurableSpace (P ≃ V) := ⊤
  have : Nonempty (P ≃ V) := ⟨τ⟩
  rw [prescription_empty, given, Finset.coe_univ, ProbabilityTheory.cond_univ]

theorem zero_statistic (m : ℕ) : MeanBound m (fun _ : P ≃ V => 0) 0 := by
  intro S τ _
  rw [mean_eq_sum_div (prescription_nonempty _ _)]
  simp

theorem zero_upper_tail {X : (P ≃ V) → ℝ} {m : ℕ} {η : ℝ}
    (hx : ∀ σ, 0 ≤ X σ) (hb : MeanBound m X 0) (hη : 0 < η)
    (S : Finset P) (τ : P ≃ V) (hs : S.card ≤ m) :
    (given (prescription S τ)).real {σ | X σ > η} = 0 := by
  have h := conditional_markov (prescription_nonempty S τ) hx hη 1
  simp only [pow_one] at h
  exact le_antisymm (h.trans (div_nonpos_of_nonpos_of_nonneg (hb S τ hs) hη.le))
    measureReal_nonneg

theorem empty_terms (η : ℝ) (hη : 0 < η) (hu : η ≤ 1 / 2)
    (S : Finset P) (τ : P ≃ V) (hs : S.card ≤ momentOrder η) :
    (given (prescription S τ)).real {σ | total (fun _ : Empty => fun _ : P ≃ V => 0) σ >
      0 + η * (1 + 0)} ≤ Real.exp (-1 / (2 * η)) := by
  have hf : LocalTerms 2 (fun _ : Empty => (∅ : Finset P))
      (fun _ : Empty => fun _ : P ≃ V => 0) := fun i => nomatch i
  apply permutation_moment_tail hf hη hu _ S τ hs
  apply MeanBound.of_le
  intro σ
  simp [total]

theorem overlap (S T : Finset P) (τ : P ≃ V) (ht : T ⊆ S) :
    (prescription S τ).filter (fun σ => observe T σ = observe T τ) = prescription S τ := by
  rw [prescription_fiber (reference_mem S τ), Finset.union_eq_left.mpr ht]

/-- Two identical, nonconstant summands using exactly the same two-position support. -/
def repeated (_ : Fin 2) (σ : Equiv.Perm (Fin 2)) : ℝ :=
  if σ 0 < σ 1 then 1 else 0

theorem repeated_local :
    LocalTerms 2 (fun _ : Fin 2 => ({0, 1} : Finset (Fin 2))) repeated := by
  intro i
  refine ⟨fun σ => ?_, ?_, dependsOn_two 0 1 (fun x y : Fin 2 => if x < y then 1 else 0)⟩
  · unfold repeated
    split <;> norm_num
  · norm_num

theorem repeated_mean (m : ℕ) : MeanBound m (total repeated) 2 := by
  apply MeanBound.of_le
  intro σ
  have hi : ∀ i : Fin 2, repeated i σ ≤ 1 := by
    intro i
    unfold repeated
    split <;> norm_num
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans (by simp)

theorem order_exceeds_size :
    Fintype.card (Fin 2) < momentOrder (1 / 2) ∧
    Fintype.card (Fin 2) < 3 * momentOrder (1 / 2) := by
  rw [half_order, Fintype.card_fin]
  decide

theorem repeated_tail (τ : Equiv.Perm (Fin 2)) :
    (given (prescription Finset.univ τ)).real
      {σ | total repeated σ > 2 + 1 / 2 * (1 + 2)} ≤ Real.exp (-1 / (2 * (1 / 2))) :=
  permutation_moment_tail repeated_local (by norm_num) (by norm_num) (repeated_mean _)
    _ τ (by rw [half_order]; simp)

end Papers.Paper01.MomentExamples
