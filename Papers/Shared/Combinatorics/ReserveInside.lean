module

public import Papers.Shared.Combinatorics.ReserveCandidates

@[expose] public section

noncomputable section

namespace Papers.Shared.Reserve

open scoped Classical

variable {H J : Type*} [Fintype J] {S : Finset H} {t : ℕ}

def Flexible (C : J → Finset H) (S X : Finset H) (t : ℕ) : Prop :=
  X ⊆ S ∧ X.card = Fintype.card J - t ∧
    ∀ Y ⊆ S, Y.card = t → Disjoint X Y →
      ∃ f : J ↪ H, ∀ i, f i ∈ X ∪ Y ∧ f i ∈ C i

/-- An ambient version of the slack Hall reserve. Only elements of S need
pairwise coverage. -/
theorem reserve_inside (C : J → Finset H) (ht : t ≤ Fintype.card J)
    (hs : ∀ i, C i ⊆ S) (hc : ∀ i, Fintype.card J ≤ (C i).card)
    (hp : ∀ x ∈ S, ∀ y ∈ S, t < (Finset.univ.filter fun i => x ∈ C i ∧ y ∈ C i).card) :
    ∃ X, Flexible C S X t := by
  let : DecidableEq ↥S := fun a b => Classical.propDecidable (a = b)
  let T : J → Finset ↥S := fun i => (C i).subtype (· ∈ S)
  have h₁ (i) : Fintype.card J ≤ (T i).card := by
    rw [show T i = (C i).subtype (· ∈ S) from rfl,Finset.card_subtype,
      Finset.filter_eq_self.mpr (hs i)]
    exact hc i
  have h₂ (x y : ↥S) :
      t < (Finset.univ.filter fun i => x ∈ T i ∧ y ∈ T i).card := by
    simpa only [T,Finset.mem_subtype] using hp x x.property y y.property
  obtain ⟨X,hx,hh⟩ := of_candidates T ht h₁ h₂
  let e : ↥S ↪ H := Function.Embedding.subtype (· ∈ S)
  refine ⟨X.map e,?_,(Finset.card_map ..).trans hx,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact x.property
  intro Y hY hy hd
  let Z : Finset ↥S := Y.subtype (· ∈ S)
  have hz : Z.map e = Y := (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hY)
  have hz' : Z.card = t := by rw [← Finset.card_map (f := e),hz,hy]
  obtain ⟨b,hb⟩ := hh Z hz' ((Finset.disjoint_map e).mp (by rwa [hz]))
  let f : J ↪ H := b.symm.toEmbedding.trans ((Function.Embedding.subtype (· ∈ X ∪ Z)).trans e)
  refine ⟨f,fun i => ?_⟩
  have hi := hb (b.symm i)
  rw [b.apply_symm_apply] at hi
  refine ⟨?_,Finset.mem_subtype.mp hi⟩
  rw [← hz,← Finset.map_union]
  exact Finset.mem_map.mpr ⟨_,(b.symm i).property,rfl⟩

end Papers.Shared.Reserve
