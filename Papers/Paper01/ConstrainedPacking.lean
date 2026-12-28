module

public import Papers.Shared.GraphTheory.ListedEdges
public import Papers.Shared.GraphTheory.Packing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace Papers.Paper01

open Papers.Shared
open scoped Classical

/-- A fixed target set or a source vertex whose image selects a neighborhood. -/
abbrev GraphTest (V W : Type*) := Finset V × (Finset W ⊕ V)

/-- Exactly one side supplies the lists, which need not be symmetric. -/
abbrev ExtraEdges (V W : Type*) := (V → Finset V) ⊕ (W → Finset W)

variable {V W : Type*}

/-- A test is counted once even when x belongs to S and is also its marked vertex. -/
def testOccurrences (tests : Finset (GraphTest V W)) (x : V) : ℕ :=
  (tests.filter fun p => x ∈ p.1 ∨ p.2 = Sum.inr x).card

theorem testOccurrences_marked_singleton (S : Finset V) (x : V) :
    testOccurrences ({(S, Sum.inr x)} : Finset (GraphTest V W)) x = 1 := by
  simp [testOccurrences, Finset.filter_singleton]

def testTarget [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : V ≃ W) (target : Finset W ⊕ V) : Finset W :=
  match target with
  | .inl Z => Z
  | .inr z => G'.neighborFinset (e z)

/-- The number of assignments in a rectangle under the same bijection. -/
def rectangleHits (e : V ≃ W) (S : Finset V) (Z : Finset W) : ℕ :=
  (S.map e.toEmbedding ∩ Z).card

/-- Reverse a fixed test when the orientation of the packing is reversed. -/
theorem rectangleHits_symm (e : V ≃ W) (S : Finset V) (Z : Finset W) :
    rectangleHits e.symm Z S = rectangleHits e S Z := by
  unfold rectangleHits
  rw [← Finset.card_map e.toEmbedding, Finset.map_inter]
  have he : (Z.map e.symm.toEmbedding).map e.toEmbedding = Z := by
    ext w
    simp
  rw [he, Finset.inter_comm]

def AugmentedPacking (G : SimpleGraph V) (G' : SimpleGraph W)
    (extra : ExtraEdges V W) (e : V ≃ W) : Prop :=
  match extra with
  | .inl E => IsPacking (addListedEdges G E) G' e
  | .inr E => IsPacking G (addListedEdges G' E) e

/-- All conclusions refer to the same assignment. Targets use the original graph. -/
def ConstrainedPacking [Fintype W] (σ : ℝ) (G : SimpleGraph V) (G' : SimpleGraph W)
    [DecidableRel G'.Adj] (forbid : V → W → Prop) (tests : Finset (GraphTest V W))
    (extra : ExtraEdges V W) : Prop :=
  ∃ e : V ≃ W, IsPacking G G' e ∧ (∀ x, ¬ forbid x (e x)) ∧
    AugmentedPacking G G' extra e ∧
    ∀ p ∈ tests, (rectangleHits e p.1 (testTarget G' e p.2) : ℝ) ≤ (Real.log σ) ^ 2

theorem ConstrainedPacking.packs [Fintype W] {σ : ℝ} {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {forbid : V → W → Prop}
    {tests : Finset (GraphTest V W)} {extra : ExtraEdges V W}
    (h : ConstrainedPacking σ G G' forbid tests extra) : Packs G G' := by
  obtain ⟨e, he, _⟩ := h
  exact ⟨e, he⟩

end Papers.Paper01
