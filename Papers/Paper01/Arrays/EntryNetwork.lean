module

public import Papers.Paper01.Rounds.SelectRound
public import Papers.Paper01.Retention

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}

def axes (L : Layout P X J) (e : P × X) := col L e.1 ∪ row L e.2

theorem mem_axes :
    i ∈ axes L e ↔ i ∈ entries L ∧ (i.1 = e.1 ∨ i.2 = e.2) := by
  rw [axes,Finset.mem_union,mem_col,mem_row,and_or_left]

theorem axes_square (he : e ∈ entries L) :
    axes L e ⊆ square L (L.slot e.1) := by
  intro i hi
  obtain ⟨h,ht⟩ := mem_axes.mp hi
  rw [mem_square, (mem_entries L i).mp h]
  rcases ht with h₁|h₂
  · simp [h₁]
  have hh := ((mem_entries L i).mp h).symm.trans
    ((congrArg (rowIndex L) h₂).trans ((mem_entries L e).mp he))
  exact ⟨hh,hh⟩

theorem axes_disjoint (A : Problem L) (e : P × X) :
    Disjoint (axes L e) (A.I e) := by
  refine Finset.disjoint_left.mpr fun i hi hk => ?_
  obtain ⟨hc,hr⟩ := A.separate hk
  exact (mem_axes.mp hi).2.elim (Ne.symm hc) (Ne.symm hr)

theorem line_valid (L : Layout P X J) (l : X ⊕ P) : line L l ⊆ entries L :=
  (line_square L l).trans (square_subset L _)

theorem line_axes (he : e ∈ line L l) : line L l ⊆ axes L e := by
  intro i hi
  refine mem_axes.mpr ⟨line_valid _ _ hi,?_⟩
  cases l with
  | inl x => exact Or.inr (((mem_row L i x).mp hi).2.trans ((mem_row L e x).mp he).2.symm)
  | inr p => exact Or.inl (((mem_col L i p).mp hi).2.trans ((mem_col L e p).mp he).2.symm)

def Problem.adjacents (A : Problem L) (e : P × X) :=
  if e ∈ entries L then axes L e ∪ A.I e else {e}

theorem adjacents_symm (h : i ∈ A.adjacents e) : e ∈ A.adjacents i := by
  by_cases he : e ∈ entries L
  · rw [Problem.adjacents,ite_eq_left he,Finset.mem_union] at h
    rcases h with hh|hh
    · obtain ⟨hi,hm⟩ := mem_axes.mp hh
      rw [Problem.adjacents,ite_eq_left hi]
      exact Finset.mem_union_left _ (mem_axes.mpr ⟨he,hm.imp Eq.symm Eq.symm⟩)
    rw [Problem.adjacents,ite_eq_left (A.valid e hh)]
    exact Finset.mem_union_right _ (A.symm hh)
  rw [Problem.adjacents,ite_eq_right he,Finset.mem_singleton] at h
  subst i
  simp [Problem.adjacents,he]

/-- Outside the arrays use isolated zero-weight coordinates. -/
def Problem.net (A : Problem L) : Network (P × X) where
  near := A.adjacents
  self i := by
    by_cases hi : i ∈ entries L
    · rw [Problem.adjacents,ite_eq_left hi]
      exact Finset.mem_union_left _ (mem_axes.mpr ⟨hi,.inl rfl⟩)
    simp [Problem.adjacents,hi]
  symm := adjacents_symm

theorem near_entry (A : Problem L) (he : e ∈ entries L) :
    A.net.near e = axes L e ∪ A.I e := ite_eq_left he

theorem near_out (A : Problem L) (he : e ∉ entries L) : A.net.near e = {e} :=
  ite_eq_right he

theorem near_valid (he : e ∈ entries L) (hi : i ∈ A.net.near e) : i ∈ entries L := by
  rw [near_entry A he] at hi
  exact (Finset.mem_union.mp hi).elim (fun h => (mem_axes.mp h).1) (fun h => A.valid e h)

theorem line_near (A : Problem L) (he : e ∈ line L l) : line L l ⊆ A.net.near e := by
  rw [near_entry A (line_valid _ _ he)]
  exact (line_axes he).trans Finset.subset_union_left

/-- Pick an order before sampling, preserving the existing equality decision on pairs. -/
abbrev entryOrder (P X : Type*) [Fintype P] [Fintype X] : LinearOrder (P × X) :=
  let c : DecidableEq (P × X) := inferInstance
  let ord := LinearOrder.lift' (Fintype.equivFin (P × X)) (Fintype.equivFin _).injective
  { ord with
    toDecidableEq := c
    compare_eq_compareOfLessAndEq := by
      rw [show c = ord.toDecidableEq from Subsingleton.elim ..]
      exact ord.compare_eq_compareOfLessAndEq }

end Papers.Paper01.Arrays
