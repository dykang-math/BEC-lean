module

public import Papers.Paper01.Blocks.GraphProblem

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

/-- Candidate sets for a marked test are determined by the opposite block. -/
def candidates (L : Layout P X J) (π : P ≃ V) (F : SimpleGraph V) [DecidableRel F.Adj] :
    Finset V ⊕ X → Finset (Finset V)
  | .inl Z => {Z}
  | .inr z => (colsAt L π (rowIndex L z)).image (fun v => F.neighborFinset v)

def graphTests (L : Layout P X J) (π : P ≃ V) (F : SimpleGraph V) [DecidableRel F.Adj]
    (T : Finset (GraphTest X V)) : Finset (Finset (P × X)) :=
  T.biUnion fun t => (candidates L π F t.2).image (rectangle L π t.1)

theorem mem_graphTests {S : Finset (P × X)} :
    S ∈ graphTests L π F T ↔
      ∃ t ∈ T, ∃ Z ∈ candidates L π F t.2, rectangle L π t.1 Z = S := by
  simp only [graphTests,Finset.mem_biUnion,Finset.mem_image]

omit [Fintype V] [Fintype X] in
theorem column_image (he : (p,x) ∈ entries L) (π : P ≃ V) :
    π p ∈ colsAt L π (rowIndex L x) :=
  Finset.mem_image.mpr ⟨p,(mem_slots L p _).mpr ((mem_entries L (p,x)).mp he).symm,rfl⟩

omit [Fintype X] in
theorem target_mem (a : X ≃ P) (ha : ∀ x, (a x,x) ∈ entries L)
    (π : P ≃ V) (F : SimpleGraph V) [DecidableRel F.Adj] (t : Finset V ⊕ X) :
    testTarget F (a.trans π) t ∈ candidates L π F t := by
  cases t with
  | inl Z => exact Finset.mem_singleton_self Z
  | inr z => exact Finset.mem_image.mpr ⟨_,column_image (ha z) π,rfl⟩

omit [Fintype V] in
theorem hits_le_inter {M : Finset (P × X)} (a : X ≃ P)
    (ha : ∀ x, (a x,x) ∈ M) (hm : M ⊆ entries L) (π : P ≃ V)
    (U : Finset X) (Z : Finset V) :
    rectangleHits (a.trans π) U Z ≤ (M ∩ rectangle L π U Z).card := by
  let f : P × X → V := fun i => π i.1
  apply le_trans _ (Finset.card_image_le (s := M ∩ rectangle L π U Z) (f := f))
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hh,hz⟩ := Finset.mem_inter.mp hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hh
  exact Finset.mem_image.mpr ⟨(a x,x),Finset.mem_inter.mpr ⟨ha x,
    (rectangle_iff _ _ _ _ _).mpr ⟨hm (ha x),hx,hz⟩⟩,rfl⟩

end Papers.Paper01.Blocks
