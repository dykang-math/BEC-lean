module

public import Papers.Shared.Probability.LawMixture
public import Papers.Shared.Probability.DrawPotential
public import Papers.Shared.Analysis.CoinExponential

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.Coins

variable {Ω : Type*} [Fintype Ω] {p : Law Ω} {f : Ω → ℝ} {a b t u : ℝ}

/-- Conditional exponential control for centered observations. -/
theorem Law.centered_exp (he : p.avg f = a) (hb : b ≤ 1)
    (hd : ∀ ω, |t*(f ω-a)| ≤ b) :
    p.avg (fun ω => Real.exp (t*(f ω-a))) ≤ 1+b^2 := by
  refine le_trans (p.avg_mono (g := fun ω => 1+t*(f ω-a)+b^2) ?_) ?_
  · intro ω _
    apply (exp_quadratic ((hd ω).trans hb)).trans
    exact add_le_add le_rfl (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t*(f ω-a))) (hd ω) 2)
  rw [p.avg_add,p.avg_add,p.avg_mul,p.avg_sub,p.avg_const,p.avg_const,p.avg_const,he]
  simp

theorem Law.centered_potential {I : Type*} [Fintype I] {x z : I → ℝ}
    {y : Ω → I → ℝ} {j : ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (ht : ε ≤ 1/2) (hr : ε ≤ b^2) (hb : b ≤ 1)
    (ha : ∀ i, p.avg (fun ω => y ω i) = x i)
    (hd : ∀ i ω, |t*(y ω i-x i)| ≤ b) :
    p.avg (fun ω => potential (b^2) j (fun i => t*(y ω i-z i))) ≤
      (1-ε)*potential (b^2) (j+1) (fun i => t*(x i-z i)) := by
  apply Law.potential_step he ht hr
  intro i
  simp only [← mul_sub,sub_sub_sub_cancel_right]
  exact p.centered_exp (ha i) hb (hd i)

end Papers.Shared.Draws
