module

public import Papers.Shared.Probability.ResidualBijection
public import Papers.Shared.Probability.ConditionalMeans

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- A second restriction of a finite uniform law, with the normalizing event explicit. -/
theorem given_restrict {C B : Finset Ω} (hc : C.Nonempty) (hb : B.Nonempty)
    (E U : Set Ω) (he : (C.filter fun x => x ∈ E) = B) :
    (given B).real U = (given C).real (U ∩ E) / (given C).real E := by
  rw [given_real hc, given_real hc, given_real hb, he, div_div_div_cancel_right₀
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hc) : 0 < (C.card : ℝ)).ne']
  congr 3
  rw [← he]
  ext x
  simp [and_assoc, and_comm]

omit [Fintype Γ] in
theorem given_push_restrict {C B : Finset Ω} {D : Finset Γ} (hc : C.Nonempty)
    (hb : B.Nonempty) (f : Ω → Γ)
    (hf : ∀ E, (given C).real (f ⁻¹' E) = (Listed.law Γ).real E)
    (he : ∀ x, x ∈ C ∧ f x ∈ D ↔ x ∈ B) (U : Set Γ) :
    (given B).real (f ⁻¹' U) = (given D).real U := by
  let : MeasurableSpace Γ := ⊤
  have hD : MeasurableSet (D : Set Γ) := by trivial
  have hh : (C.filter fun x => x ∈ f ⁻¹' (D : Set Γ)) = B := by
    ext x
    rw [Finset.mem_filter]
    exact he x
  rw [given_restrict hc hb _ _ hh, ← Set.preimage_inter, hf, hf, given,
    cond_real_eq_ratio hD]

variable {P V : Type*} [Fintype P] [Fintype V] (T : Finset P) (τ : P ≃ V)

/-- Keep just the members outside a revealed set, now indexed in the residual space. -/
def remainingSet (T S : Finset P) : Finset (Remaining T) :=
  Finset.univ.filter fun p => p.val ∈ S

theorem mem_remainingSet (S : Finset P) (p : Remaining T) :
    p ∈ remainingSet T S ↔ p.val ∈ S := by simp [remainingSet]

theorem remainingSet_card (S : Finset P) : (remainingSet T S).card = (S \ T).card := by
  apply Finset.card_bij (fun p _ => p.val)
  · exact fun p hp => Finset.mem_sdiff.mpr ⟨(mem_remainingSet _ _ _).mp hp,p.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro x hx
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hx
    exact ⟨⟨x,ht⟩,(mem_remainingSet _ _ _).mpr hs,rfl⟩

theorem remainingSet_le (S : Finset P) : (remainingSet T S).card ≤ S.card := by
  rw [remainingSet_card]
  exact Finset.card_le_card Finset.sdiff_subset

/-- Values fixed earlier and exposed again need no new prescription. -/
theorem residual_filter (S : Finset P) :
    ∀ σ, σ ∈ prescription T τ ∧ residualMap T τ σ ∈
      prescription (remainingSet T S) (residualMap T τ τ) ↔ σ ∈ prescription (S ∪ T) τ := by
  intro σ
  constructor
  · rintro ⟨ht,hs⟩
    apply mem_prescription.mpr
    intro p hp
    by_cases h : p ∈ T
    · exact mem_prescription.mp ht p h
    have h₁ : p ∈ S := (Finset.mem_union.mp hp).resolve_right h
    have he := mem_prescription.mp hs ⟨p,h⟩ ((mem_remainingSet _ _ _).mpr h₁)
    exact (residualMap_apply T τ σ ht ⟨p,h⟩).symm.trans
      ((congrArg Subtype.val he).trans (residualMap_apply T τ τ (reference_mem _ _) _))
  · intro h
    have ht := prescription_antitone Finset.subset_union_right τ h
    refine ⟨ht,mem_prescription.mpr ?_⟩
    intro p hp
    apply Subtype.ext
    rw [residualMap_apply T τ σ ht, residualMap_apply T τ τ (reference_mem _ _)]
    exact mem_prescription.mp h p.val (Finset.mem_union_left _ ((mem_remainingSet _ _ _).mp hp))

theorem residual_given (S : Finset P) (U : Set (Residual T τ)) :
    (given (prescription (S ∪ T) τ)).real (residualMap T τ ⁻¹' U) =
      (given (prescription (remainingSet T S) (residualMap T τ τ))).real U :=
  given_push_restrict (C := prescription T τ) (B := prescription (S ∪ T) τ)
    (D := prescription (remainingSet T S) (residualMap T τ τ))
    (prescription_nonempty _ _) (prescription_nonempty _ _)
    (residualMap T τ) (residual_probability T τ) (residual_filter T τ S) U

/-- For locations disjoint from the exposed block all hits lie in the residual range. -/
theorem residual_hits {A : Finset P} (Z : Finset V) (ha : Disjoint A T)
    {σ : P ≃ V} (hσ : σ ∈ prescription T τ) :
    ((remainingSet (T.image τ) Z) ∩ (remainingSet T A).image (residualMap T τ σ)).card =
      (Z ∩ A.image σ).card := by
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    obtain ⟨hz,hm⟩ := Finset.mem_inter.mp hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_inter.mpr ⟨(mem_remainingSet _ _ _).mp hz,
      Finset.mem_image.mpr ⟨p.val,(mem_remainingSet _ _ _).mp hp,
        (residualMap_apply T τ σ hσ p).symm⟩⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro v hv
    obtain ⟨hz,hm⟩ := Finset.mem_inter.mp hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    let r : Remaining T := ⟨p,Finset.disjoint_left.mp ha hp⟩
    have he : (residualMap T τ σ r).val = σ p := residualMap_apply T τ σ hσ r
    refine ⟨residualMap T τ σ r, Finset.mem_inter.mpr ⟨?_,?_⟩, he⟩
    · exact (mem_remainingSet _ _ _).mpr (he.symm ▸ hz)
    · exact Finset.mem_image_of_mem _ ((mem_remainingSet _ _ _).mpr hp)

end Papers.Shared.PermutationStats
