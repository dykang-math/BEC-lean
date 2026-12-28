module

public import Papers.Paper01.ConstrainedPacking
public import Mathlib.Data.Finset.Prod

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical

variable {V W : Type*}

/-- Fixed tests replacing dynamic targets after a reversal of the packing. -/
def reversedNeighborhoodTests [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sets : Finset (Finset W)) : Finset (GraphTest V W) :=
  (Finset.univ ×ˢ sets).image fun p => (G.neighborFinset p.1, Sum.inl p.2)

/-- For a given y only the neighbors of y can contribute first coordinates. -/
theorem testOccurrences_reversedNeighborhoodTests_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sets : Finset (Finset W)) (y : V) :
    testOccurrences (reversedNeighborhoodTests G sets) y ≤ G.degree y * sets.card := by
  let f : V × Finset W → GraphTest V W := fun p => (G.neighborFinset p.1, Sum.inl p.2)
  unfold testOccurrences
  refine (Finset.card_le_card (t := (G.neighborFinset y ×ˢ sets).image f) ?_).trans ?_
  · intro p hp
    obtain ⟨hp, hy⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨w, S⟩, hw, rfl⟩ := Finset.mem_image.mp hp
    have hwy : G.Adj w y := by simpa using hy
    exact Finset.mem_image.mpr ⟨(w, S), Finset.mem_product.mpr
      ⟨(G.mem_neighborFinset y w).mpr hwy.symm, (Finset.mem_product.mp hw).2⟩, rfl⟩
  · exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, G.card_neighborFinset_eq_degree])

theorem testOccurrences_union_le (A B : Finset (GraphTest V W)) (y : V) :
    testOccurrences (A ∪ B) y ≤ testOccurrences A y + testOccurrences B y := by
  unfold testOccurrences
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

end Papers.Paper01
