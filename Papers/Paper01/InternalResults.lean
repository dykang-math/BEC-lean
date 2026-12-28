module

public import Papers.Paper01.ManyProof
public import Papers.Paper01.BothProof
public import Papers.Paper01.StabilityProof
public import Papers.Paper01.Theorem11
public import Papers.Paper01.Corollary13

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.GraphCounts

/-- The regime where both maximum degrees are large, with no lower bound on the order. -/
theorem largeDegreeBEC : LargeDegreeBEC :=
  largeDegreeBEC_of_structural_results lemma31 proposition32 proposition33

/-- All five conclusions, including the right-hand asymptotic, without the
bounded smaller maximum degree theorem. -/
theorem corollary13 : Corollary13 :=
  corollary13_of_largeDegreeBEC largeDegreeBEC

/-- The only external input is needed in the bounded-degree range. -/
theorem theorem11_of_kimLiu13 (h : KimLiu13) : Theorem11 :=
  theorem11_of_largeDegreeBEC_and_kimLiu largeDegreeBEC h

theorem all_main_results_of_kimLiu13 (h : KimLiu13) :
    Theorem11 ∧ Theorem12 ∧ Corollary13 :=
  ⟨theorem11_of_kimLiu13 h,theorem12,corollary13⟩

end Papers.Paper01
