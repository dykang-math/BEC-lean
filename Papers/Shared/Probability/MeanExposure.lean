module

public import Papers.Shared.Probability.ProductExposure

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {Ω A I : Type*} [Fintype Ω] [Fintype A] {C : Finset Ω} {D : Finset A} {c : ℝ}

theorem mean_product_swap (hc : C.Nonempty) (hd : D.Nonempty) (f : Ω × A → ℝ) :
    mean (C ×ˢ D) f = mean (D ×ˢ C) (fun z => f (z.2, z.1)) := by
  rw [mean_eq_sum_div (hc.product hd), mean_eq_sum_div (hd.product hc),
    Finset.sum_product, Finset.sum_product, Finset.sum_comm, Finset.card_product,
    Finset.card_product, mul_comm C.card]

theorem mean_sum_bound (hc : C.Nonempty) (f : Ω → ℝ) :
    mean C f ≤ c ↔ (∑ x ∈ C, f x) ≤ ∑ _ ∈ C, c := by
  rw [mean_le_iff_sum_le hc, Finset.sum_const, nsmul_eq_mul, mul_comm c]

/-- Average fiber bounds over the value of an observation of the first draw. -/
theorem mean_product_observe [DecidableEq I] (hc : C.Nonempty) (hd : D.Nonempty)
    (g : Ω → I) (f : Ω × A → ℝ)
    (h : ∀ ρ ∈ C, mean ((C.filter fun x => g x = g ρ) ×ˢ D) f ≤ c) :
    mean (C ×ˢ D) f ≤ c := by
  have hm : ∀ x ∈ C, g x ∈ C.image g := fun x hx => Finset.mem_image_of_mem _ hx
  rw [mean_sum_bound (hc.product hd), Finset.sum_product, Finset.sum_product,
    ← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to hm (fun _ => ∑ _ ∈ D, c)]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hi
  have hn : (C.filter fun x => g x = g ρ).Nonempty := ⟨ρ,Finset.mem_filter.mpr ⟨hρ,rfl⟩⟩
  simpa only [Finset.sum_product] using (mean_sum_bound (hn.product hd) f).mp (h ρ hρ)

variable {P V : Type*} [Fintype P] [Fintype V]

theorem mean_product_reveal (S T : Finset P) (τ : P ≃ V) (hd : D.Nonempty)
    (f : (P ≃ V) × A → ℝ)
    (h : ∀ ρ ∈ prescription S τ, mean (prescription (S ∪ T) ρ ×ˢ D) f ≤ c) :
    mean (prescription S τ ×ˢ D) f ≤ c := by
  apply mean_product_observe (prescription_nonempty _ _) hd (observe T)
  intro ρ hρ
  rw [prescription_fiber hρ]
  exact h ρ hρ

theorem mean_product_inverse (S : Finset P) (τ : P ≃ V) (v : V) (hd : D.Nonempty)
    (f : (P ≃ V) × A → ℝ)
    (h : ∀ ρ ∈ prescription S τ,
      mean (prescription (insert (ρ.symm v) S) ρ ×ˢ D) f ≤ c) :
    mean (prescription S τ ×ˢ D) f ≤ c := by
  apply mean_product_observe (prescription_nonempty _ _) hd (fun σ => σ.symm v)
  intro ρ hρ
  rw [inverse_fiber hρ]
  exact h ρ hρ

end Papers.Shared.PermutationStats
