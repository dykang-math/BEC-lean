module

public import Papers.Shared.Probability.CoinSupport

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

theorem Bias.witness {I : Type*} [Fintype I] (p : Bias I) {E : Set (I → Bool)}
    (h : 0 < p.law.real E) : ∃ x ∈ E, 0 < p.mass x := by
  have hp : 0 < p.avg (fun x => flag (x ∈ E)) := by
    rw [p.avg_flag]
    exact h
  by_contra! he
  apply hp.not_ge
  apply Finset.sum_nonpos
  intro x _
  by_cases hx : x ∈ E
  · simpa [flag,hx] using he x hx
  simp [flag,hx]

end Papers.Shared.Coins
