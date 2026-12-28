module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

noncomputable section

namespace Papers.Shared

open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two nonadjacent vertices have a common neighbor once every
degree reaches half the order. The statement includes the empty graph. -/
theorem preconnected_half (hd : ∀ v, Fintype.card V ≤ 2 * G.degree v) :
    G.Preconnected := by
  intro x y
  by_cases h : G.Adj x y
  · exact h.reachable
  have he : x ∉ G.neighborFinset x ∪ G.neighborFinset y := by
    simp [SimpleGraph.mem_neighborFinset,mt SimpleGraph.Adj.symm h]
  have hu := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ _)
    |>.mpr ⟨x,Finset.mem_univ _,he⟩)
  rw [Finset.card_univ] at hu
  have hm := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hm
  obtain ⟨z,hz⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset x ∩ G.neighborFinset y).card by
      have hx := hd x
      have := hd y
      omega)
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hz
  exact ((G.mem_neighborFinset _ _).mp hx).reachable.trans ((G.mem_neighborFinset _ _).mp hy).symm.reachable

omit [DecidableRel G.Adj] in
theorem component_order (h : G.Preconnected) (C : G.ConnectedComponent) :
    Nat.card ↥C.supp = Fintype.card V := by
  have he : C.supp = Set.univ := by
    ext v
    simp only [Set.mem_univ,iff_true,C.mem_supp_iff]
    exact h.subsingleton_connectedComponent.elim _ _
  rw [he,Nat.card_congr (Equiv.Set.univ V),Nat.card_eq_fintype_card]

end Papers.Shared
