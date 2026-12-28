module

public import Papers.Paper01.InternalResults
public import Papers.Paper01.KimLiuProof

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared

/-- Theorem 1.1. One positive order threshold works for both graphs
    throughout the full range of the degree product condition. -/
theorem theorem11 : Theorem11 :=
  theorem11_of_kimLiu13 kimLiu13

/-- All three main results, with no remaining research assumptions. -/
theorem all_main_results : Theorem11 ∧ Theorem12 ∧ Corollary13 :=
  ⟨theorem11, theorem12, corollary13⟩

end Papers.Paper01
