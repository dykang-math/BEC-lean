module

public import Papers.Paper01.KimLiu.ReservedRemainder

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}
variable {ℓ : ℕ} {C : J → Finset W} {Q : Finset (Finset W)}

omit [Fintype W] [DecidableRel G.Adj] in
theorem family_factor (hc : Fintype.card J = N)
    (h : ∀ j, C j ⊆ U ∧ G.IsNClique (r+1) (C j))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    Factor G U (r+1) N := by
  have hi : Function.Injective C := by
    intro i j e
    by_contra hne
    have hh := hd i j hne
    rw [e] at hh
    have h₀ := disjoint_self.mp hh
    have := (h j).2.card_eq
    simp [h₀] at this
  refine ⟨Finset.univ.image C,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,hc],?_,?_⟩
  · intro T hT
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
    exact h _
  intro A hA B hB hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
  exact hd i j (fun e => hn (congrArg C e))

omit [Fintype W] [DecidableRel G.Adj] in
theorem singleton_factor (G : SimpleGraph W) (hn : U.card = N) :
    Factor G U 1 N := by
  refine family_factor (C := fun i : ↥U => {i.val}) ((Fintype.card_coe U).trans hn)
    (fun i => ⟨Finset.singleton_subset_iff.mpr i.property,?_⟩) ?_
  · simp [SimpleGraph.isNClique_iff]
  intro i j hn
  simp [show i.val ≠ j.val from fun h => hn (Subtype.ext h)]

/- A Hall obstruction would be a clique subfamily larger than the list
    available to any one clique. Count a distinct nonneighbor in each. -/
omit [Fintype W] in
theorem extension_hall (ha : A.card = Fintype.card J) (hb : (r+1)*h ≤ A.card)
    (h₁ : ∀ x ∈ U, miss G x A ≤ h) (h₂ : ∀ y ∈ A, miss G y U ≤ h)
    (hc : ∀ j, C j ⊆ U ∧ (C j).card = r)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (K : Finset J) :
    K.card ≤ (K.biUnion fun j => commonIn G (C j) A).card := by
  rcases K.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  by_cases hs : A ⊆ K.biUnion fun j => commonIn G (C j) A
  · exact (Finset.card_le_univ K).trans (ha.ge.trans (Finset.card_le_card hs))
  obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp hs
  have hh (j) (hj : j ∈ K) : ∃ x ∈ C j, ¬ G.Adj y x := by
    by_contra! hf
    exact hn (Finset.mem_biUnion.mpr ⟨j,hj,mem_commonIn.mpr ⟨hy,hf⟩⟩)
  choose f hf he using fun j : ↥K => hh j.val j.property
  have hin : Function.Injective f := by
    intro j k h
    by_contra ne
    exact Finset.disjoint_left.mp (hd j k (fun e => ne (Subtype.ext e))) (hf j) (h.symm ▸ hf k)
  have hk : K.card ≤ h := by
    have hsub : Finset.univ.image f ⊆ U.filter (fun x => ¬ G.Adj y x) := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨(hc j).1 (hf j),he j⟩
    have := (Finset.card_le_card hsub).trans (h₂ y hy)
    rwa [Finset.card_image_of_injective _ hin,Finset.card_univ,Fintype.card_coe] at this
  have hl := common_lower_uniform G (U := C i) (S := A) fun x hx => h₁ x ((hc i).1 hx)
  rw [(hc i).2] at hl
  rw [add_mul,one_mul] at hb
  exact le_trans (show K.card ≤ (commonIn G (C i) A).card by omega)
    (Finset.card_le_card (Finset.subset_biUnion_of_mem (fun j => commonIn G (C j) A) hi))

end Papers.Paper01.KimLiu
