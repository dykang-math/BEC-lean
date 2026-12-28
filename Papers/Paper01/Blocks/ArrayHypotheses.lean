module

public import Papers.Paper01.Blocks.GraphSizes
public import Papers.Paper01.Blocks.GraphBans
public import Papers.Paper01.Blocks.Maxima
public import Papers.Paper01.Blocks.RecoverPacking

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

universe u

variable {P J : Type*} {X V : Type u} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

variable [Fintype J]


/-- All five hypotheses use exactly the same two bijections. -/
theorem Ready.arrays (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    Hypotheses (graphProblem (D.layout σ) π G F R E)
      (graphTests (D.layout σ) π F T) 3 (o+3) s ζ ζ' q :=
  ⟨h.parameters,h.a1,h.a2,h.a3,h.a4,h.a5⟩

end Papers.Paper01.Blocks
