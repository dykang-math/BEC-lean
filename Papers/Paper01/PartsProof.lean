module

public import Papers.Paper01.Parts.Decomposition
public import Papers.Paper01.Parts.SmallEpsilon
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats
open Parts

/-- Lemma 6.1. All tie choices in the greedy construction satisfy C1-C4. -/
def Lemma61 : Prop :=
  ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ k : ℕ, s₀ ≤ k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], k ≤ D G →
    ∀ γ : ℝ, 0 < γ → γ ≤ (structuralEpsilon k)^100 →
      (∃ Z, Centers G (structuralEpsilon k) γ Z) ∧
        ∀ Z, Centers G (structuralEpsilon k) γ Z → Decomposition G (structuralEpsilon k) γ Z

theorem lemma61 : Lemma61 := by
  obtain ⟨s₀,h₀,hε⟩ := epsilon_threshold (show 0 < (1:ℝ)/32 by norm_num)
  refine ⟨s₀,h₀,?_⟩
  intro k hk V _ G _ _ γ hg ht
  have h := scale_of_pow (structuralEpsilon_pos k) (hε k hk) hg ht
  obtain ⟨Z,g⟩ := h.decompose G
  exact ⟨⟨Z,g.centers⟩,fun _ c => c.decomposition h⟩

end Papers.Paper01
