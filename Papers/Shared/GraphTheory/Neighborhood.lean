module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace Papers.Shared

variable {V : Type*} (G : SimpleGraph V)

def closedNeighborhood (v : V) : Set V :=
  insert v (G.neighborSet v)

/- Cardinalities below are used on finite vertex types. -/

noncomputable def degreeInto (v : V) (S : Set V) : ℕ :=
  (G.neighborSet v ∩ S).ncard

noncomputable def inducedEdges (S : Set V) : ℕ :=
  Nat.card (G.induce S).edgeSet

noncomputable def orderedNeighborhoodEdges (v : V) : ℕ :=
  Nat.card (G.induce (G.neighborSet v)).Dart

theorem orderedNeighborhoodEdges_eq_twice [Fintype V] (v : V) :
    orderedNeighborhoodEdges G v = 2 * inducedEdges G (G.neighborSet v) := by
  classical
  let J := G.induce (G.neighborSet v)
  change Nat.card J.Dart = 2 * Nat.card J.edgeSet
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, J.card_edgeSet]
  exact J.dart_card_eq_twice_card_edges

theorem orderedNeighborhoodEdges_eq_zero_of_triangleFree (h : G.CliqueFree 3) (v : V) :
    orderedNeighborhoodEdges G v = 0 := by
  have hind := G.isIndepSet_neighborSet_of_triangleFree h v
  let J := G.induce (G.neighborSet v)
  have hempty : IsEmpty J.Dart := by
    refine ⟨fun d => ?_⟩
    have hadj : G.Adj d.fst.val d.snd.val := d.adj
    exact hind d.fst.property d.snd.property hadj.ne hadj
  change Nat.card J.Dart = 0
  simp

variable [Fintype V] [DecidableRel G.Adj]

theorem orderedNeighborhoodEdges_le_degree_sq (v : V) :
    orderedNeighborhoodEdges G v ≤ G.degree v ^ 2 := by
  let J := G.induce (G.neighborSet v)
  change Nat.card J.Dart ≤ G.degree v ^ 2
  rw [Nat.card_eq_fintype_card, ← G.card_neighborSet_eq_degree, sq, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective SimpleGraph.Dart.toProd
    (fun _ _ => SimpleGraph.Dart.ext _ _)

theorem orderedNeighborhoodEdges_le_maxDegree_sq (v : V) :
    orderedNeighborhoodEdges G v ≤ G.maxDegree ^ 2 :=
  (orderedNeighborhoodEdges_le_degree_sq G v).trans
    (Nat.pow_le_pow_left (G.degree_le_maxDegree v) 2)

end Papers.Shared
