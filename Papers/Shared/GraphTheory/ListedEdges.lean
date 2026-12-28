module

public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace Papers.Shared

variable {V : Type*}

/-- Add undirected edges listed at either endpoint, ignoring loops. -/
def addListedEdges (G : SimpleGraph V) (E : V → Finset V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel (fun x y => y ∈ E x)

theorem addListedEdges_adj (G : SimpleGraph V) (E : V → Finset V) (x y : V) :
    (addListedEdges G E).Adj x y ↔ G.Adj x y ∨ (x ≠ y ∧ (y ∈ E x ∨ x ∈ E y)) := by
  rw [addListedEdges, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]

theorem le_addListedEdges (G : SimpleGraph V) (E : V → Finset V) : G ≤ addListedEdges G E :=
  le_sup_left

theorem adj_of_listed {G : SimpleGraph V} {E : V → Finset V} {x y : V}
    (hself : x ∉ E x) (hy : y ∈ E x) : (addListedEdges G E).Adj x y := by
  exact (addListedEdges_adj G E x y).mpr (.inr ⟨fun h => hself (h.symm ▸ hy), .inl hy⟩)

theorem addListedEdges_empty (G : SimpleGraph V) :
    addListedEdges G (fun _ => ∅) = G := by
  ext x y
  simp [addListedEdges_adj]

end Papers.Shared
