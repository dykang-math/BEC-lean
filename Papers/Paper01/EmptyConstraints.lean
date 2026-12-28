module

public import Papers.Paper01.GraphLemmaStatements

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

variable {V W : Type*} {σ ζ ζ' q B B' : ℝ}

theorem forbiddenBounds_empty [Fintype V] [Fintype W] (N : ℕ)
    (hζ : 0 ≤ ζ) (hζ' : 0 ≤ ζ') :
    ForbiddenBounds N ζ ζ' (fun (_ : V) (_ : W) => False) := by
  constructor
  · intro x
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    positivity
  · intro v
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    positivity

theorem graphZ3_empty (Cocc : ℕ) (hσ : 0 ≤ σ) (B B' : ℝ) :
    GraphZ3 Cocc σ B B' (∅ : Finset (GraphTest V W)) := by
  refine ⟨by simp, fun x => ?_⟩
  simpa [testOccurrences] using pow_nonneg hσ Cocc

theorem extraEdgeBounds_empty [Fintype V] (hq : 0 ≤ q) (hB : 0 ≤ B) :
    ExtraEdgeBounds q B (fun _ : V => ∅) := by
  constructor
  · intro x
    exact ⟨Finset.notMem_empty x, by simpa using mul_nonneg (pow_nonneg hq 1000) hB⟩
  · intro y
    simpa using div_nonneg hB hq

theorem graphZ4_empty_left [Fintype V] [Fintype W] (hq : 0 ≤ q) (hB : 0 ≤ B) (B' : ℝ) :
    GraphZ4 q B B' (.inl (fun _ => ∅) : ExtraEdges V W) :=
  extraEdgeBounds_empty hq hB

theorem graphZ4_empty_right [Fintype V] [Fintype W] (hq : 0 ≤ q) (B : ℝ) (hB' : 0 ≤ B') :
    GraphZ4 q B B' (.inr (fun _ => ∅) : ExtraEdges V W) :=
  extraEdgeBounds_empty hq hB'

/-- The empty constraints recover ordinary packing in both directions. -/
theorem constrainedPacking_empty_iff [Fintype W] (σ : ℝ)
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G'.Adj] :
    ConstrainedPacking σ G G' (fun _ _ => False) ∅ (.inl (fun _ => ∅)) ↔ Packs G G' := by
  refine ⟨ConstrainedPacking.packs, ?_⟩
  rintro ⟨e, he⟩
  exact ⟨e, he, by simp, by simpa [AugmentedPacking, addListedEdges_empty] using he, by simp⟩

end Papers.Paper01
