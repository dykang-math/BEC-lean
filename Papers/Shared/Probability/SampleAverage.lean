module

public import Papers.Shared.Probability.WeightedPermutation
public import Papers.Shared.Probability.ExposeValue

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {P V : Type*} [Fintype P] [Fintype V] {S : Finset P} {p : P} {f : V → ℝ}

/-- A free position samples from the unused values, without replacement. -/
theorem mean_at_free (τ : P ≃ V) (hp : p ∉ S) (f : V → ℝ) :
    mean (prescription S τ) (fun σ => f (σ p)) =
      (∑ v ∈ (S.image τ)ᶜ, f v) / freeSize S := by
  let g := fun (v : V) (σ : P ≃ V) => f v * flag (σ p = v)
  have he : (fun σ : P ≃ V => f (σ p)) = fun σ => ∑ v, g v σ := by
    funext σ
    simp [g, flag]
  rw [he, mean_sum _ _ g, ← Finset.sum_filter_of_ne (p := fun v => v ∉ S.image τ)]
  · rw [show Finset.univ.filter (fun v => v ∉ S.image τ) = (S.image τ)ᶜ by ext; simp,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    unfold g
    rw [mean_mul, mean_flag (prescription_nonempty _ _), given_one hp (Finset.mem_compl.mp hv)]
    simp
  · intro v _ hv hm
    unfold g at hv
    rw [mean_mul, mean_flag (prescription_nonempty _ _), given_used hp hm, mul_zero] at hv
    exact hv rfl

def weightedValue (a : P → ℝ) (f : V → ℝ) (p : P) (σ : P ≃ V) : ℝ :=
  a p * f (σ p)

omit [Fintype P] [Fintype V] in
theorem weightedValue_local {a : P → ℝ} (ha : ∀ p, 0 ≤ a p) (hf : ∀ v, 0 ≤ f v) :
    LocalTerms 2 (fun p => {p}) (weightedValue a f) := by
  intro p
  exact ⟨fun σ => mul_nonneg (ha p) (hf _), by simp, dependsOn_one p (fun v => a p * f v)⟩

theorem weightedValue_mean_le (S : Finset P) (τ : P ≃ V) {a : P → ℝ}
    (ha : ∀ p, 0 ≤ a p) (hf : ∀ v, 0 ≤ f v) (hu : ∀ v, f v ≤ 1) :
    mean (prescription S τ) (total (weightedValue a f)) ≤
      (∑ p ∈ S, a p) + (∑ p ∈ Sᶜ, a p) * (∑ v, f v) / freeSize S := by
  unfold total
  rw [mean_sum _ _ (weightedValue a f), ← S.sum_add_sum_compl, mul_div_assoc, Finset.sum_mul]
  apply add_le_add
  · exact Finset.sum_le_sum fun p _ => mean_le_on (prescription_nonempty _ _)
      fun σ _ => mul_le_of_le_one_right (ha p) (hu (σ p))
  apply Finset.sum_le_sum
  intro p hp
  unfold weightedValue
  rw [mean_mul, mean_at_free τ (Finset.mem_compl.mp hp), freeSize_cast]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hf v)
    (by positivity)) (ha p)

/-- Averages over a nonempty set of positions. -/
def sampleWeight (A : Finset P) (p : P) : ℝ :=
  if p ∈ A then (A.card : ℝ)⁻¹ else 0

omit [Fintype P] in
theorem sampleWeight_nonneg (A : Finset P) (p : P) : 0 ≤ sampleWeight A p := by
  unfold sampleWeight
  split <;> positivity

theorem sum_sampleWeight {A : Finset P} (hA : A.Nonempty) : ∑ p, sampleWeight A p = 1 := by
  simp only [sampleWeight, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hA)).ne'

omit [Fintype V] in
theorem sampleAverage_eq (A : Finset P) (f : V → ℝ) (σ : P ≃ V) :
    total (weightedValue (sampleWeight A) f) σ = (∑ v ∈ A.image σ, f v) / A.card := by
  rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h), div_eq_inv_mul, Finset.mul_sum]
  simp only [total, weightedValue, sampleWeight, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

end Papers.Shared.PermutationStats
