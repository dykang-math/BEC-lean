module

public import Papers.Paper01.RoundTail
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
     {Φ : (I → Bool) → ℝ} {f : I → ℝ}

def forecast (J w : I → ℝ) (r : ℕ) (i : I) := J i + (1 - ρ^r) * w i

def margin (S : Finset I) (v : I → ℝ) := max (1 - ∑ i ∈ S, v i) 0

def addChosen (D : Network I) (J : I → ℝ) (x : I → Bool) (i : I) :=
  J i + chosen D x i

theorem rho_le_one : ρ ≤ 1 := by norm_num [ρ,θ]

theorem future_nonneg (r : ℕ) : 0 ≤ 1 - ρ^r :=
  sub_nonneg.mpr (pow_le_one₀ rho_pos.le rho_le_one)

variable [Fintype I]

def after (D : Network I) (J w : I → ℝ) (p : Bias I) (r : ℕ) (x : I → Bool) :=
  forecast (addChosen D J x) (renew D w p x) r

theorem Round.after_ge (h : Round D w p) (r : ℕ) (x : I → Bool) (i : I) :
    chosen D x i ≤ after D 0 w p r x i := by
  simp only [after,forecast,addChosen,Pi.zero_apply,zero_add]
  exact le_add_of_nonneg_right (mul_nonneg (future_nonneg _) (h.renew_nonneg x i))

theorem Round.expected_after (h : Round D w p) (J : I → ℝ) (r : ℕ) (i : I) :
    p.avg (fun x => after D J w p r x i) = forecast J w (r+1) i := by
  unfold after forecast addChosen
  rw [p.avg_add,p.avg_add,p.avg_const,h.expected,p.avg_mul,h.expected_renew,pow_succ]
  generalize ρ^r = t
  unfold ρ
  ring

theorem Round.expected_margin (h : Round D w p) (J : I → ℝ) (r : ℕ) (S : Finset I) :
    margin S (forecast J w (r+1)) ≤ p.avg (fun x => margin S (after D J w p r x)) := by
  apply max_le
  · have he := p.avg_mono (f := fun x => 1 - ∑ i ∈ S, after D J w p r x i)
      (g := fun x => margin S (after D J w p r x)) (fun _ => le_max_left ..)
    rw [p.avg_sub,p.avg_const,p.avg_sum S (fun i x => after D J w p r x i)] at he
    simpa only [h.expected_after] using he
  exact p.avg_nonneg fun _ => le_max_right ..

end Papers.Paper01.Rounds
