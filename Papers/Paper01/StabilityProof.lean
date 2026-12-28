module

public import Papers.Paper01.GraphPackingProof
public import Papers.Paper01.GraphLemmaReduction
public import Papers.Paper01.Stability

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats
/-- The obstruction threshold is uniform in both graph orders and vertex types. -/
theorem lemma31 : Lemma31 :=
  lemma31_of_lemma41 lemma41

/-- All three sufficient conditions hold at one positive threshold. -/
theorem theorem12 : Theorem12 :=
  theorem12_of_lemma31 lemma31

theorem triangleFree_stability :
    ∃ dStar : ℕ, 0 < dStar ∧ ObstructionAt dStar ∧ StabilityAt dStar ∧ TriangleFreeAt dStar :=
  triangleFree_of_lemma31 lemma31

end Papers.Paper01
