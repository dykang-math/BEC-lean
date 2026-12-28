module

public import Papers.Shared.Probability.DrawMoment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}
  {m : ℕ} {d : Ω → Fin m → V} {S Z : Finset V} {P : ℝ} {s : ℝ}

/-- A miss at a test means strictly more than half the logarithmic allowance. -/
def fails (s : ℝ) (Z : Finset V) (y : Fin m → V) :=
  (Real.log s)^2/2 < ((Finset.univ.image y ∩ Z).card : ℝ)

def rareBound (s : ℝ) := Real.exp (-(Real.log s)^2/4)

theorem draw_moment_small (hs : 0 < s) (hl : 384 ≤ Real.log s)
    (hm : (m:ℝ)+1 ≤ s^2) :
    ((m:ℝ)+1)^48 ≤ Real.exp ((Real.log s)^2/2) * rareBound s := by
  apply (pow_le_pow_left₀ (by positivity) hm 48).trans
  rw [rareBound,← Real.exp_add,← pow_mul,← Real.exp_log hs,← Real.exp_nat_mul,
    Real.log_exp,Real.exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ Real.log s)]

theorem Controlled.tail [Fintype V] (h : Controlled p d S P)
    (hz : ((Z ∩ S).card : ℝ) ≤ 4*P) (hs : 0 < s) (hl : 384 ≤ Real.log s)
    (hm : (m:ℝ)+1 ≤ s^2) :
    p.prob (fun ω => fails s Z (d ω)) ≤ rareBound s := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((Real.log s)^2/2))
  apply le_trans _ ((h.moment hz).trans (draw_moment_small hs hl hm))
  apply p.markov (fun _ => (Real.exp_pos _).le)
  intro ω he
  exact Real.exp_le_exp.mpr ((show (Real.log s)^2/2 <
    ((Finset.univ.image (d ω) ∩ Z).card : ℝ) from he).le.trans
      (Nat.cast_le.mpr (hit_card Z (d ω))))

theorem rareBound_small (hs : 0 < s) (hl : 384 ≤ Real.log s) :
    s^10 * rareBound s ≤ (s^12)⁻¹ := by
  rw [rareBound,← Real.exp_log hs,Real.log_exp,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_neg,Real.exp_le_exp]
  norm_num
  have hn : 0 ≤ Real.log s := by linarith
  linarith only [mul_le_mul_of_nonneg_right hl hn,hn]

end Papers.Shared.Draws
