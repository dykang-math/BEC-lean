module

public import Papers.Shared.Probability.LawMixture
public import Papers.Shared.Probability.DrawBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {E F : Ω → Prop}
  {f g : Ω → ℝ} {ε r a b : ℝ} {t : ℕ}

/-- Pick a single supported outcome that passes all tests and preserves a strict
invariant. The average on the left is computed before rejecting any outcome. -/
theorem Law.choose_below (h : p.prob (fun ω => ¬ E ω) ≤ ε)
    (hf : ∀ ω, 0 < p.mass ω → 0 ≤ f ω) (ha : p.avg f < 1-ε) :
    ∃ ω, 0 < p.mass ω ∧ E ω ∧ f ω < 1 := by
  by_contra! hn
  have he := p.avg_mono (f := fun _ => 1)
    (g := fun ω => f ω + flag (¬ E ω)) (fun ω hw => by
      by_cases hx : E ω
      · simpa [flag,hx] using hn ω hw hx
      simp [flag,hx,hf ω hw])
  rw [p.avg_const,p.avg_add] at he
  unfold Law.prob at h
  linarith

theorem Law.choose_two (h : p.prob (fun ω => ¬ E ω) ≤ ε) (he : ε < 1)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω)
    (ha : p.avg f ≤ (1-ε)*a) (hb : p.avg g ≤ (1-ε)*b) (hi : a+b < 1) :
    ∃ ω, 0 < p.mass ω ∧ E ω ∧ f ω + g ω < 1 := by
  apply Law.choose_below (f := fun ω => f ω + g ω) h
    (fun ω _ => add_nonneg (hf ω) (hg ω))
  rw [p.avg_add]
  apply (add_le_add ha hb).trans_lt
  rw [← mul_add]
  exact mul_lt_of_lt_one_right (sub_pos.mpr he) hi

/-- Exponential potential with t steps still to be taken. -/
def potential (r : ℝ) (t : ℕ) (x : I → ℝ) :=
  ∑ i, Real.exp (x i + 4*r*t)

theorem potential_nonneg (r : ℝ) (t : ℕ) (x : I → ℝ) : 0 ≤ potential r t x :=
  Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

theorem score_negative {x : I → ℝ} (hr : 0 ≤ r) (hx : potential r t x < 1) (i : I) :
    x i < 0 := by
  have hh := (Finset.single_le_sum (f := fun j => Real.exp (x j + 4*r*t))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans_lt hx
  have hc := Real.exp_lt_one_iff.mp hh
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hc

theorem Law.potential_step {x : I → ℝ} {y : Ω → I → ℝ} (he : 0 ≤ ε)
    (hs : ε ≤ 1/2) (hr : ε ≤ r)
    (hm : ∀ i, p.avg (fun ω => Real.exp (y ω i - x i)) ≤ 1+r) :
    p.avg (fun ω => potential r t (y ω)) ≤ (1-ε)*potential r (t+1) x := by
  have hh : 1+r ≤ (1-ε)*Real.exp (4*r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*r)) (by linarith :
      0 ≤ 1-ε))
    linarith only [hr,mul_le_mul_of_nonneg_right hs (he.trans hr)]
  unfold potential
  rw [p.avg_sum Finset.univ (fun i ω => Real.exp (y ω i + 4*r*t)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hj := mul_le_mul_of_nonneg_left ((hm i).trans hh)
    (Real.exp_pos (x i+4*r*t)).le
  rw [← p.avg_mul] at hj
  apply le_trans _ (hj.trans_eq ?_)
  · exact (p.avg_congr (fun ω _ => by rw [← Real.exp_add]; congr 1; ring)).le
  rw [mul_left_comm,← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

end Papers.Shared.Draws
