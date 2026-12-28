module

public import Papers.Paper01.Arrays.Problem

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats

open Arrays Blocks

/-- The two polynomial exponents are independent. There is no bound on the number
of squares. Each family may have different orders, rows and columns. -/
def PlacementAt (d o s₀ : ℕ) : Prop :=
  ∀ s : ℝ, (s₀ : ℝ) ≤ s → ∀ ζ ζ' q : ℝ,
    ∀ (P X J : Type) [Fintype P] [Fintype X] [Fintype J]
      (L : Layout P X J) (A : Problem L) (T : Finset (Finset (P × X))),
    Hypotheses A T d o s ζ ζ' q → Placement A T s

/-- Lemma 4.2, including the tests, forbidden entries and all incompatibilities. -/
def Lemma42 : Prop :=
  ∀ d o : ℕ, ∃ s₀ : ℕ, 0 < s₀ ∧ PlacementAt d o s₀

end Papers.Paper01
