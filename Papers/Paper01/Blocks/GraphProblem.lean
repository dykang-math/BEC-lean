module

public import Papers.Paper01.ChooseBlocks
public import Papers.Paper01.Arrays.Problem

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

omit [Fintype X] [Fintype V] in
theorem inArray_entry (L : Layout P X J) (π : P ≃ V) (p : P) (x : X) :
    inArray L π x (π p) ↔ (p,x) ∈ entries L := by
  rw [inArray,Equiv.symm_apply_apply,mem_entries,mem_rows]
  rfl

omit [Fintype V] in
theorem rectangle_iff (L : Layout P X J) (π : P ≃ V) (U : Finset X) (Z : Finset V)
    (i : P × X) :
    i ∈ rectangle L π U Z ↔ i ∈ entries L ∧ i.2 ∈ U ∧ π i.1 ∈ Z := by
  rcases i with ⟨p,y⟩
  rw [rectangle_mem,inArray_entry]

/-- The additional exclusions use oriented lists, not the symmetric closure. -/
def supplement (L : Layout P X J) (π : P ≃ V) (G : SimpleGraph X) [DecidableRel G.Adj]
    (F : SimpleGraph V) [DecidableRel F.Adj] (E : ExtraEdges X V) :=
  (entries L).filter fun e => (rectangle L π (rowTargets G E e.2)
    (colTargets F E (π e.1))).Nonempty

def banned (L : Layout P X J) (π : P ≃ V) (R : X → V → Prop) :=
  (entries L).filter fun e => R e.2 (π e.1)

omit [Fintype V] in
theorem clash_iff (L : Layout P X J) (π : P ≃ V) (G : SimpleGraph X)
    [DecidableRel G.Adj] (F : SimpleGraph V) (e i : P × X) :
    i ∈ incompatible L G F π e.2 (π e.1) ↔
      i ∈ entries L ∧ G.Adj e.2 i.2 ∧ F.Adj (π e.1) (π i.1) := by
  rcases i with ⟨p,y⟩
  rw [mem_incompatible,inArray_entry]

/-- Off-board coordinates have no incompatible entries, which keeps symmetry global. -/
def graphProblem (L : Layout P X J) (π : P ≃ V) (G : SimpleGraph X) [DecidableRel G.Adj]
    (F : SimpleGraph V) [DecidableRel F.Adj] (R : X → V → Prop) (E : ExtraEdges X V) :
    Problem L where
  forbidden := banned L π R ∪ supplement L π G F E
  on_board := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  I e := if e ∈ entries L then incompatible L G F π e.2 (π e.1) else ∅
  valid e i hi := by
    split at hi
    · exact ((clash_iff L π G F e i).mp hi).1
    contradiction
  symm {e i} hi := by
    split at hi
    next he =>
      obtain ⟨hm,hx,hv⟩ := (clash_iff L π G F e i).mp hi
      rw [ite_eq_left hm]
      exact (clash_iff L π G F i e).mpr ⟨he,hx.symm,hv.symm⟩
    contradiction
  separate {e i} hi := by
    split at hi
    · obtain ⟨_,hx,hv⟩ := (clash_iff L π G F e i).mp hi
      exact ⟨fun h => hv.ne (congrArg π h),hx.ne⟩
    contradiction

theorem graph_clash (he : e ∈ entries L) :
    (graphProblem L π G F R E).I e = incompatible L G F π e.2 (π e.1) :=
  ite_eq_left he

theorem graph_neighbors (he : e ∈ entries L) :
    (graphProblem L π G F R E).I e =
      rectangle L π (G.neighborFinset e.2) (F.neighborFinset (π e.1)) := by
  rw [graph_clash he]
  ext i
  rw [clash_iff,rectangle_iff,SimpleGraph.mem_neighborFinset,SimpleGraph.mem_neighborFinset]

theorem graph_gain (he : e ∈ entries L) :
    (graphProblem L π G F R E).gain e = gain L G F π e.2 (π e.1) := by
  unfold Problem.gain gain
  rw [graph_clash he]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [graph_clash ((clash_iff L π G F e i).mp hi).1]

end Papers.Paper01.Blocks
