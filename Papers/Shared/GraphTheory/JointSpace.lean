module

public import Papers.Shared.GraphTheory.InducedTests

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
variable {V I : Type*} {X A : Finset V} {v : I → ℕ} {i : I}

/-- A fixed set of vertices together with disjoint cliques of prescribed orders. -/
abbrev Point (X : Finset V) (v : I → ℕ) := ↥X ⊕ (Σ i, Fin (v i))

def seat (i : I) (j : Fin (v i)) : Point X v := .inr ⟨i,j⟩

def seatsOf (X : Finset V) (v : I → ℕ) (i : I) : Finset (Point X v) :=
  Finset.univ.image (seat i)

def sideSet (X : Finset V) (v : I → ℕ) (A : Finset V) : Finset (Point X v) :=
  (traceSet X A).image Sum.inl

theorem seat_injective (X : Finset V) (v : I → ℕ) (i : I) :
    Function.Injective (seat (X := X) (v := v) i) := by
  intro j j' hj
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hj)).2

theorem mem_seatsOf {z : Point X v} :
    z ∈ seatsOf X v i ↔ ∃ j, z = seat i j := by
  simp [seatsOf,Finset.mem_image,eq_comm]

theorem seat_mem (X : Finset V) (v : I → ℕ) (i : I) (j : Fin (v i)) :
    seat i j ∈ seatsOf X v i := mem_seatsOf.mpr ⟨_,rfl⟩

theorem seatsOf_card (X : Finset V) (v : I → ℕ) (i : I) :
    (seatsOf X v i).card = v i := by
  rw [seatsOf,Finset.card_image_of_injective _ (seat_injective ..),
    Finset.card_univ,Fintype.card_fin]

theorem mem_sideSet {z : Point X v} :
    z ∈ sideSet X v A ↔ ∃ x : ↥X, x.val ∈ A ∧ z = .inl x := by
  simp [sideSet,Finset.mem_image,mem_traceSet,eq_comm]

theorem sideSet_card [de : DecidableEq V] (X A : Finset V) (v : I → ℕ) :
    (sideSet X v A).card = (A ∩ X).card := by
  have he : de = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst de
  rw [sideSet,Finset.card_image_of_injective _ Sum.inl_injective,trace_card]
  congr 1

theorem point_card [Fintype I] (X : Finset V) (v : I → ℕ) :
    Fintype.card (Point X v) = X.card + ∑ i, v i := by
  simp [Point,Fintype.card_sigma]

def jointAdj (G : SimpleGraph V) : Point X v → Point X v → Prop
  | .inl x, .inl y => G.Adj x.val y.val
  | .inr a, .inr b => a.1 = b.1 ∧ a ≠ b
  | _, _ => False

def joint (G : SimpleGraph V) (X : Finset V) (v : I → ℕ) : SimpleGraph (Point X v) where
  Adj := jointAdj G
  symm := by
    constructor
    rintro (x|a) (y|b) he
    · exact (show G.Adj x.val y.val from he).symm
    · exact False.elim he
    · exact False.elim he
    exact And.intro he.1.symm (Ne.symm he.2)
  loopless := by
    constructor
    rintro (x|a) he
    · exact G.loopless.irrefl _ he
    exact he.2 rfl

variable [Fintype I] (G : SimpleGraph V)

theorem seat_neighbors (j : Fin (v i)) :
    (joint G X v).neighborFinset (seat i j) ⊆ seatsOf X v i := by
  rintro (x|⟨k,l⟩) hz
  · exact False.elim ((SimpleGraph.mem_neighborFinset ..).mp hz)
  have he := (SimpleGraph.mem_neighborFinset ..).mp hz
  have hk : i = k := he.1
  subst k
  exact seat_mem ..

theorem side_neighbors [Fintype V] [DecidableRel G.Adj] (x : ↥X) :
    (joint G X v).neighborFinset (.inl x) = sideSet X v (G.neighborFinset x.val) := by
  ext z
  cases z with
  | inl y =>
    rw [SimpleGraph.mem_neighborFinset,mem_sideSet]
    simp
    rfl
  | inr y =>
    rw [SimpleGraph.mem_neighborFinset,mem_sideSet]
    simp [joint,jointAdj]

end Papers.Shared.GraphCounts
