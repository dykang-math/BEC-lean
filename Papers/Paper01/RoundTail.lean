module

public import Papers.Paper01.Rounds.Concentration

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared.Coins Rounds

universe u

/-- Lemma 5.3. The cutoff depends only on the fixed bound for the weighted sum.
Any positive real scale is allowed, including 1 and the orders of the arrays. -/
def Lemma53 : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ Q : ℝ, 0 < Q ∧
    ∀ q h : ℝ, 0 < q → q ≤ Q → 0 < h →
    ∀ (I : Type u) [Fintype I] [LinearOrder I] (D : Network I) (w : I → ℝ) (p : Bias I),
    Round D w p →
    ∀ (Φ : (I → Bool) → ℝ) (f : I → ℝ), Changes D w p Φ f →
    (∀ i, 0 ≤ f i ∧ f i ≤ q^90/h) → (∑ i, w i * f i) ≤ C →
    p.law.real {x | q^2 < |Φ x - p.avg Φ|} ≤ 2 * Real.exp (-h/(2*q))

theorem lemma53 : Lemma53.{u} := by
  intro C hC
  refine ⟨tailLimit C,tailLimit_pos hC,?_⟩
  intro q h hq hu hh I _ _ D w p hr Φ f hc hf ht
  exact hc.tail hr hC hq hu hh hf ht

end Papers.Paper01
