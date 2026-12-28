module

public import Papers.Shared.Probability.DrawPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {E F : Ω → Prop}
  {f g : Ω → ℝ} {ε r a b : ℝ} {t : ℕ}

variable {s K : ℝ}

/-- The least integer violating the budget is at least this real threshold. -/
def barrier (s K : ℝ) := max 1 ((s^8)⁻¹*K)

def strike (s K : ℝ) (u : I → ℕ) (i : I) :=
  32 * Real.log s * ((u i:ℝ) - barrier s K)

def risk (s K : ℝ) (t : ℕ) (u : I → ℕ) := potential (s^12)⁻¹ t (strike s K u)

def tally (u : I → ℕ) (A : Finset I) (i : I) := if i ∈ A then u i + 1 else u i

theorem risk_clear {u : I → ℕ} (hs : 8 ≤ s) (hk : 0 ≤ K)
    (h : risk s K t u < 1) (i : I) : (u i:ℝ) ≤ (s^8)⁻¹*K := by
  have hp : 0 < s := by linarith
  have ht := score_negative (x := strike s K u) (r := (s^12)⁻¹) (by positivity) h i
  have hl := Real.log_pos (show 1 < s by linarith)
  have hx : (u i:ℝ) < barrier s K :=
    sub_neg.mp (neg_of_mul_neg_right ht (by positivity))
  rcases lt_max_iff.mp hx with hh|hh
  · have hz : u i = 0 := Nat.eq_zero_of_le_zero (by
      have : u i < 1 := by exact_mod_cast hh
      omega)
    rw [hz,Nat.cast_zero]
    positivity
  exact hh.le

theorem tolerance (hs : 8 ≤ s) : (s^12)⁻¹ ≤ 1/2 := by
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((show 2 ≤ s by linarith).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ s) (by decide : 1 ≤ 12)))

theorem rare_growth (hs : 0 < s) (hl : 384 ≤ Real.log s) :
    Real.exp (32*Real.log s) * rareBound s ≤ (s^12)⁻¹ := by
  rw [rareBound,← Real.exp_log hs,Real.log_exp,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_neg,Real.exp_le_exp]
  norm_num
  have hn : 0 ≤ Real.log s := by linarith
  linarith only [mul_le_mul_of_nonneg_right hl hn,hn]

theorem Law.risk_step (hs : 8 ≤ s) (hl : 384 ≤ Real.log s) (u : I → ℕ)
    {A : Ω → Finset I} (ht : ∀ i, p.prob (fun ω => i ∈ A ω) ≤ rareBound s) :
    p.avg (fun ω => risk s K t (tally u (A ω))) ≤ (1-(s^12)⁻¹)*risk s K (t+1) u := by
  have hp : 0 < s := by linarith
  apply Law.potential_step (x := strike s K u) (y := fun ω => strike s K (tally u (A ω)))
    (by positivity) (tolerance hs) le_rfl
  intro i
  apply le_trans (b := p.avg (fun ω => 1 + Real.exp (32*Real.log s)*flag (i ∈ A ω)))
  · apply p.avg_mono
    intro ω _
    by_cases h : i ∈ A ω
    · have he : strike s K (tally u (A ω)) i - strike s K u i = 32*Real.log s := by
        simp [strike,tally,h]
        ring
      simp [he,flag,h]
    simp [strike,tally,flag,h]
  rw [p.avg_add,p.avg_const,p.avg_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (ht i) (Real.exp_pos _).le).trans
    (rare_growth hp hl))

end Papers.Shared.Draws
