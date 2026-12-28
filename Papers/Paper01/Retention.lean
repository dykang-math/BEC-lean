module

public import Papers.Paper01.Arrays.Retained
public import Papers.Paper01.ArrayPlacement

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats

open Arrays Blocks

/-- The fixed permutation matrices are represented by the chosen row numbering.
All empty tests can be dropped since they have zero mass and zero hits. -/
def RetainAt (d o s₀ : ℕ) (c₁ c C : ℝ) : Prop :=
  ∀ s : ℝ, (s₀ : ℝ) ≤ s → ∀ ζ ζ' q : ℝ,
    ∀ (P X J : Type) [Fintype P] [Fintype X] [Fintype J]
      (L : Layout P X J) (A : Problem L) (T : Finset (Finset (P × X))),
    Hypotheses A T d o s ζ ζ' q →
    ∃ M, Retained A (enlarged A T) s ζ ζ' q c₁ c C M

/-- Lemma 5.1. The main rectangle coefficient is absolute. The other uniform
constants and the threshold may depend on the polynomial exponents. -/
def Lemma51 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ d o : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ s₀ : ℕ, 0 < s₀ ∧ RetainAt d o s₀ c₁ c C

end Papers.Paper01
