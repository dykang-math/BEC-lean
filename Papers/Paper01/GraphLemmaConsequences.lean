module

public import Papers.Paper01.GraphLemmaReduction
public import Papers.Paper01.MainResults

@[expose] public section

namespace Papers.Paper01

theorem theorem12_of_lemma41 (h41 : Lemma41) : Theorem12 :=
  theorem12_of_lemma31 (lemma31_of_lemma41 h41)

/-- One degree threshold gives obstruction, stability and the triangle-free case. -/
theorem triangleFree_of_lemma41 (h41 : Lemma41) :
    ∃ dStar : ℕ, 0 < dStar ∧ ObstructionAt dStar ∧ StabilityAt dStar ∧ TriangleFreeAt dStar :=
  triangleFree_of_lemma31 (lemma31_of_lemma41 h41)

theorem largeDegreeBEC_of_lemma41_and_propositions
    (h41 : Lemma41) (h32 : Proposition32) (h33 : Proposition33) :
    LargeDegreeBEC :=
  largeDegreeBEC_of_structural_results (lemma31_of_lemma41 h41) h32 h33

theorem theorem11_of_lemma41_and_structural_results
    (h41 : Lemma41) (h32 : Proposition32) (h33 : Proposition33) (hKL : KimLiu13) :
    Theorem11 :=
  theorem11_of_structural_results (lemma31_of_lemma41 h41) h32 h33 hKL

theorem corollary13_of_lemma41_and_propositions
    (h41 : Lemma41) (h32 : Proposition32) (h33 : Proposition33) :
    Corollary13 :=
  corollary13_of_structural_results (lemma31_of_lemma41 h41) h32 h33

theorem stability_and_threshold_of_lemma41_and_propositions
    (h41 : Lemma41) (h32 : Proposition32) (h33 : Proposition33) :
    Theorem12 ∧ Corollary13 :=
  stability_and_threshold_of_structural_results (lemma31_of_lemma41 h41) h32 h33

theorem all_main_results_of_lemma41_and_structural_results
    (h41 : Lemma41) (h32 : Proposition32) (h33 : Proposition33) (hKL : KimLiu13) :
    Theorem11 ∧ Theorem12 ∧ Corollary13 :=
  all_main_results_of_structural_results (lemma31_of_lemma41 h41) h32 h33 hKL

end Papers.Paper01
