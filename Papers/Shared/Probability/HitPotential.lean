module

public import Papers.Shared.Probability.ManageDraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {E : Ω → Prop}
  {ε a : ℝ} {n j : ℕ}

/-- Lower tails of adaptive indicators. Only a lower bound under the
current law is needed. -/
theorem Law.hit_exp (h : 4*a ≤ p.prob E) :
    p.avg (fun ω => Real.exp (2*a - flag (E ω))) ≤ 1 := by
  have hh : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp 1])
  refine le_trans (p.avg_mono (g := fun ω =>
    Real.exp (2*a)*(1-(1/2)*flag (E ω))) ?_) ?_
  · intro ω _
    rw [sub_eq_add_neg,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases he : E ω
    · simp only [flag,ite_eq_left he]
      linarith
    simp [flag,he]
  rw [p.avg_mul,p.avg_sub,p.avg_const,p.avg_mul]
  apply le_trans _ (show Real.exp (2*a)*Real.exp (-(2*a)) ≤ 1 by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change 1-1/2*p.prob E ≤ _
  exact le_trans (by linarith only [h]) (Real.add_one_le_exp _)

/-- At the end j = 0 the score detects any deficit below a*n hits. -/
def deficitScore (a : ℝ) (n j : ℕ) (v : I → ℕ) (i : I) : ℝ :=
  a*n - 2*a*j - v i

def increase (v : I → ℕ) (E : I → Prop) (i : I) :=
  if E i then v i + 1 else v i

theorem Law.deficit_step (v : I → ℕ) {E : Ω → I → Prop} (he : 0 ≤ ε) (ht : ε ≤ 1/2)
    (h : ∀ i, 4*a ≤ p.prob (fun ω => E ω i)) :
    p.avg (fun ω => potential ε j (deficitScore a n j (increase v (E ω)))) ≤
      (1-ε)*potential ε (j+1) (deficitScore a n (j+1) v) := by
  apply Law.potential_step he ht le_rfl
  intro i
  refine le_trans (p.avg_congr (g := fun ω => Real.exp (2*a-flag (E ω i))) ?_).le
    ((p.hit_exp (h i)).trans (le_add_of_nonneg_right he))
  intro ω _
  congr 1
  by_cases hi : E ω i <;> simp [deficitScore,increase,flag,hi] <;> ring

theorem hit_count {v : I → ℕ} (he : 0 ≤ ε)
    (hc : potential ε 0 (deficitScore a n 0 v) < 1) (i : I) : a*n < v i := by
  have hh := score_negative he hc i
  simpa [deficitScore,sub_neg] using hh

end Papers.Shared.Draws
