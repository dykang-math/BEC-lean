module

public import Papers.Paper01.Parts.UnitBounds
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats
open Parts

/-- Lemma 6.3 for either side, uniformly over all candidate matchings and part parameters. -/
def Lemma63 : Prop :=
  ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ k : ℕ, s₀ ≤ k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (γ a : ℝ) (f : Frame G (structuralEpsilon k)),
    0 < γ → γ ≤ (structuralEpsilon k)^100 → Candidates f γ a → UnitBounds f γ a

theorem lemma63 : Lemma63 := by
  obtain ⟨s₀,h₀,hε⟩ := epsilon_threshold (show 0 < (1:ℝ)/32 by norm_num)
  refine ⟨s₀,h₀,?_⟩
  intro k hk V _ G _ γ a f hg ht h
  exact h.unit_bounds (scale_of_pow (structuralEpsilon_pos k) (hε k hk) hg ht)

end Papers.Paper01
