module

public import Papers.Paper01.Bijections.PartValues
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

/-- A forbid triggered by a neighboring vertex of a particular batch. -/
def sees (G : SimpleGraph V) (Y : Finset V) (x : V) := ∃ y ∈ Y, G.Adj x y

def blockedValues (G : SimpleGraph V) (A : Side V I J) (i : I) (j : J) :=
  (A.values i).filter (sees G (A.batch j))

def Marked (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J)
    (i : I) (p : J ⊕ W) : Prop :=
  match p with
  | .inl j => (markedSet G ε A i j).Nonempty
  | .inr _ => False

def choices (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J)
    (i : I) (p : J ⊕ W) : Finset V :=
  if Marked G ε A i p then
    Sum.elim (fun j => A.values i \ blockedValues G A i j) (fun _ => A.values i) p
  else A.values i

def markedColumns (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (C : I → J → Prop) (i : I) :=
  (line C i).filter fun j => (markedSet G ε A i j).Nonempty

omit [Fintype I] [Fintype W] in
theorem choices_sub (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J)
    (i : I) (p : J ⊕ W) : choices G ε A i p ⊆ A.values i := by
  unfold choices
  split
  · cases p with
    | inl j => exact Finset.sdiff_subset
    | inr _ => exact Finset.Subset.refl _
  exact Finset.Subset.refl _

omit [Fintype I] [Fintype W] in
theorem unrestricted (hn : ¬Marked G ε A i p) : choices G ε A i p = A.values i :=
  ite_eq_right hn

omit [Fintype I] [Fintype W] in
theorem at_batch (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J)
    (i : I) (x : W) : choices G ε A i (.inr x) = A.values i :=
  unrestricted (fun h => h)

omit [Fintype I] [Fintype W] in
theorem at_marked (hm : (markedSet G ε A i j).Nonempty) (W : Type*) :
    choices G ε A i (Sum.inl (β := W) j) = A.values i \ blockedValues G A i j :=
  ite_eq_left hm

omit [Fintype I] in
theorem Lines.marks (h : Lines G F ε T A B C) (he : Room ε T) (i) :
    ((markedColumns G ε A C i).card:ℝ) ≤ ε^45*width G := by
  let M := markedColumns G ε A C i
  have hb : M.biUnion A.batch ⊆ (A.part i)ᶜ := by
    intro x hx
    obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_compl.mpr fun hz => h.vacant i j
      (mem_line.mp (Finset.mem_filter.mp hj).1) ⟨x,Finset.mem_inter.mpr ⟨hz,hy⟩⟩
  have ha (j) (hj : j ∈ M) : ε^15*width G ≤ arcs G (A.part i) (A.batch j) := by
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hx
    rw [arcs_symm]
    exact hv.le.trans (Finset.single_le_sum (f := fun x => into G x (A.part i))
      (fun _ _ => into_nonneg ..) hu)
  have hm := Finset.sum_le_sum ha
  rw [Finset.sum_const,nsmul_eq_mul,disjoint_arcs G _ _ _ h.divided.unique] at hm
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos he.pos 15) (width_pos G))
  refine hm.trans ((arcs_mono G (Finset.Subset.refl _) hb).trans ((h.cut i).trans_eq ?_))
  rw [show (60:ℕ) = 45+15 by decide,pow_add,sq]
  ring

end Papers.Paper01.Table
