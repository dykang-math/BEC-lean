module

public import Papers.Shared.Probability.MomentTail

@[expose] public section

namespace Papers.Paper01

open Papers.Shared.PermutationStats
open scoped Classical

universe u v

/-- Lemma 4.5 for a uniform permutation, with a conditional first-moment hypothesis. -/
def Lemma45 : Prop :=
  ∀ (P : Type u) [Fintype P] (I : Type v) [Fintype I]
    (f : I → Equiv.Perm P → ℝ) (D : I → Finset P) (η ν : ℝ),
    LocalTerms 2 D f → 0 < η → η ≤ 1 / 2 →
    let ℓ := ⌈(η ^ 2)⁻¹⌉₊
    let X := fun σ => ∑ i, f i σ
    (∀ (T : Finset P) (ρ : Equiv.Perm P), T.card ≤ 3 * ℓ →
      mean (prescription T ρ) X ≤ ν) →
    ∀ (S : Finset P) (τ : Equiv.Perm P), S.card ≤ ℓ →
      (given (prescription S τ)).real {σ | X σ > ν + η * (1 + ν)} ≤ Real.exp (-1 / (2 * η))

theorem lemma45 : Lemma45.{u,v} := by
  intro P _ I _ f D η ν hf hη hu ℓ X hb S τ hs
  exact permutation_moment_tail hf hη hu (ν := ν) hb S τ hs

end Papers.Paper01
