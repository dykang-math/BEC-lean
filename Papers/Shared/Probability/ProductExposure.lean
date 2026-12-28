module

public import Papers.Shared.Probability.ExposeValue

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

variable {Ω A I : Type*} [Fintype Ω] [Fintype A]
  {C : Finset Ω} {D : Finset A} {c : ℝ}

/-- Interchange the draws without changing probabilities. -/
theorem given_swap (hc : C.Nonempty) (hd : D.Nonempty) (U : Set (Ω × A)) :
    (given (C ×ˢ D)).real U = (given (D ×ˢ C)).real {z | (z.2, z.1) ∈ U} := by
  have h := mean_flag (hc.product hd) (fun z => z ∈ U)
  change mean _ _ = (given (C ×ˢ D)).real U at h
  rw [← h, ← mean_flag (hd.product hc),
    mean_eq_sum_div (hc.product hd), mean_eq_sum_div (hd.product hc),
    Finset.sum_product, Finset.sum_product, Finset.sum_comm, Finset.card_product,
    Finset.card_product, mul_comm C.card]

theorem given_product_fst (hc : C.Nonempty) (hd : D.Nonempty) (U : Set Ω) :
    (given (C ×ˢ D)).real {z | z.1 ∈ U} = (given C).real U := by
  rw [given_swap hc hd]
  exact given_product_snd hd hc U

/-- Condition on a finite observation of the first coordinate only. -/
theorem given_product_observe [DecidableEq I] (hc : C.Nonempty) (hd : D.Nonempty)
    (f : Ω → I) (U : Set (Ω × A))
    (h : ∀ ρ ∈ C, (given ((C.filter fun x => f x = f ρ) ×ˢ D)).real U ≤ c) :
    (given (C ×ˢ D)).real U ≤ c := by
  have hm : ∀ x ∈ C, f x ∈ C.image f := fun x hx => Finset.mem_image_of_mem _ hx
  rw [given_le_iff_indicator _ (hc.product hd), Finset.sum_product, Finset.sum_product,
    ← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to hm (fun _ => ∑ _ ∈ D, c)]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hi
  have hn : (C.filter fun x => f x = f ρ).Nonempty := ⟨ρ,Finset.mem_filter.mpr ⟨hρ,rfl⟩⟩
  simpa only [Finset.sum_product] using
    (given_le_iff_indicator _ (hn.product hd) _ _).mp (h ρ hρ)

variable {P V : Type*} [Fintype P] [Fintype V] {S : Finset P} {τ ρ : P ≃ V}

theorem inverse_fiber (hρ : ρ ∈ prescription S τ) (v : V) :
    ((prescription S τ).filter fun σ => σ.symm v = ρ.symm v) =
      prescription (insert (ρ.symm v) S) ρ := by
  ext σ
  rw [Finset.mem_filter, mem_prescription, mem_prescription]
  constructor
  · rintro ⟨ha,hb⟩ p hp
    rcases Finset.mem_insert.mp hp with rfl|hs
    · rw [ρ.apply_symm_apply, ← hb, σ.apply_symm_apply]
    · exact (ha p hs).trans (mem_prescription.mp hρ p hs).symm
  · intro h
    exact ⟨fun p hp => (h p (Finset.mem_insert_of_mem hp)).trans (mem_prescription.mp hρ p hp),
      σ.injective (by rw [σ.apply_symm_apply, h _ (Finset.mem_insert_self _ _),
        ρ.apply_symm_apply])⟩

theorem given_product_reveal (S T : Finset P) (τ : P ≃ V) (hd : D.Nonempty)
    (U : Set ((P ≃ V) × A))
    (h : ∀ ρ ∈ prescription S τ, (given (prescription (S ∪ T) ρ ×ˢ D)).real U ≤ c) :
    (given (prescription S τ ×ˢ D)).real U ≤ c := by
  apply given_product_observe (prescription_nonempty _ _) hd (observe T)
  intro ρ hρ
  rw [prescription_fiber hρ]
  exact h ρ hρ

theorem given_product_inverse (S : Finset P) (τ : P ≃ V) (v : V) (hd : D.Nonempty)
    (U : Set ((P ≃ V) × A))
    (h : ∀ ρ ∈ prescription S τ,
      (given (prescription (insert (ρ.symm v) S) ρ ×ˢ D)).real U ≤ c) :
    (given (prescription S τ ×ˢ D)).real U ≤ c := by
  apply given_product_observe (prescription_nonempty _ _) hd (fun σ => σ.symm v)
  intro ρ hρ
  rw [inverse_fiber hρ]
  exact h ρ hρ

end Papers.Shared.PermutationStats
