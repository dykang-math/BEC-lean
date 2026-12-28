module

public import Papers.Paper01.Theorem11
public import Papers.Paper01.Stability
public import Papers.Paper01.Corollary13

@[expose] public section

namespace Papers.Paper01

theorem corollary13_of_structural_results
    (h31 : Lemma31) (h32 : Proposition32) (h33 : Proposition33) :
    Corollary13 :=
  corollary13_of_largeDegreeBEC (largeDegreeBEC_of_structural_results h31 h32 h33)

/-- Neither conclusion needs the bounded-degree result of Kim and Liu. -/
theorem stability_and_threshold_of_structural_results
    (h31 : Lemma31) (h32 : Proposition32) (h33 : Proposition33) :
    Theorem12 ∧ Corollary13 :=
  ⟨theorem12_of_lemma31 h31, corollary13_of_structural_results h31 h32 h33⟩

theorem all_main_results_of_structural_results
    (h31 : Lemma31) (h32 : Proposition32) (h33 : Proposition33) (hKL : KimLiu13) :
    Theorem11 ∧ Theorem12 ∧ Corollary13 :=
  ⟨theorem11_of_structural_results h31 h32 h33 hKL,
    stability_and_threshold_of_structural_results h31 h32 h33⟩

end Papers.Paper01
