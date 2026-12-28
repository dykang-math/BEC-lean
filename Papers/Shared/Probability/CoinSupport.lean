module

public import Papers.Shared.Probability.CoinTail

@[expose] public section

noncomputable section

namespace Papers.Shared.Coins

open scoped Classical

open MeasureTheory PermutationStats

variable {I : Type*} [Fintype I] (p : Bias I)
  {f g : (I → Bool) → ℝ}

/-- Ignore values at coordinates that can never be proposed. -/
def Bias.live (p : Bias I) (ω : I → Bool) (i : I) :=
  if p.prob i = 0 then false else ω i

theorem Bias.live_pos (hp : ∀ i, p.prob i < 1) (ω : I → Bool) :
    0 < p.mass (p.live ω) := by
  apply Finset.prod_pos
  intro i _
  by_cases hi : p.prob i = 0
  · simp [Bias.live,Bias.bit,hi]
  cases h : ω i
  · simpa [Bias.live,Bias.bit,h,hi] using sub_pos.mpr (hp i)
  simpa [Bias.live,Bias.bit,h,hi] using (p.nonneg i).lt_of_ne (Ne.symm hi)

theorem Bias.live_eq {ω : I → Bool} (h : 0 < p.mass ω) : p.live ω = ω := by
  funext i
  unfold Bias.live
  split
  next hi =>
    cases hk : ω i
    · rfl
    have hh : p.mass ω = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Bias.bit,hk,hi])
    exact (h.ne' hh).elim
  rfl

theorem Bias.avg_support (h : ∀ ω, 0 < p.mass ω → f ω = g ω) : p.avg f = p.avg g := by
  unfold Bias.avg
  apply Finset.sum_congr rfl
  intro ω _
  rcases (p.mass_nonneg ω).eq_or_lt with he|hp
  · rw [← he,mul_zero,mul_zero]
  rw [h ω hp]

theorem Bias.live_avg (f : (I → Bool) → ℝ) : p.avg (fun ω => f (p.live ω)) = p.avg f :=
  p.avg_support (fun _ h => congrArg f (p.live_eq h))

theorem Bias.live_real (E : (I → Bool) → Prop) :
    p.law.real {ω | E (p.live ω)} = p.law.real {ω | E ω} := by
  rw [← p.avg_flag, ← p.avg_flag]
  exact p.live_avg (fun ω => flag (E ω))

omit [Fintype I] in
theorem Bias.live_true {ω : I → Bool} {i : I} (h : p.live ω i = true) :
    ω i = true := by
  unfold Bias.live at h
  split at h
  · contradiction
  exact h

omit [Fintype I] in
theorem Bias.live_congr {ω τ : I → Bool} {i : I} (h : ω i = τ i) :
    p.live ω i = p.live τ i := by
  rw [Bias.live,Bias.live,h]

end Papers.Shared.Coins
