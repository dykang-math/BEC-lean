module

public import Papers.Paper01.Rounds.ProposalExists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

theorem quiet_loss (D : Network I) (S : Finset I) (x : I → Bool) :
    1 - ∑ i ∈ S, chosen D x i ≤ flag (quiet D S x) := by
  by_cases h : quiet D S x
  · rw [flag,ite_eq_left h]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => flag_nonneg _)
  rw [flag,ite_eq_right h,sub_nonpos]
  unfold quiet at h
  push Not at h
  obtain ⟨i,hi,hw⟩ := h
  exact le_trans (by simp [chosen,flag,hw] : 1 ≤ chosen D x i)
    (Finset.single_le_sum (f := chosen D x) (fun _ _ => flag_nonneg _) hi)

variable [Fintype I]

def stay (D : Network I) (p : Bias I) (S : Finset I) :=
  p.avg fun x => flag (quiet D S x)

def factor (D : Network I) (w : I → ℝ) (p : Bias I) (i : I) :=
  ρ * w i / stay D p (D.near i)

def renew (D : Network I) (w : I → ℝ) (p : Bias I) (x : I → Bool) (i : I) :=
  factor D w p i * flag (quiet D (D.near i) x)

theorem Round.stay_lower (h : Round D w p) (S : Finset I) :
    1 - θ * (∑ i ∈ S, w i) ≤ stay D p S := by
  have hb := p.avg_mono (quiet_loss D S)
  rw [p.avg_sub,p.avg_const,p.avg_sum S (fun i x => chosen D x i)] at hb
  simp only [h.expected,← Finset.mul_sum] at hb
  exact hb

theorem Round.stay_near (h : Round D w p) (i : I) :
    ρ^4 < stay D p (D.near i) := by
  apply lt_of_lt_of_le _ (h.stay_lower _)
  unfold ρ θ
  linarith only [h.total i]

theorem Round.stay_pos (h : Round D w p) (i : I) :
    0 < stay D p (D.near i) :=
  (pow_pos rho_pos 4).trans (h.stay_near i)

theorem Round.factor_nonneg (h : Round D w p) (i : I) :
    0 ≤ factor D w p i :=
  div_nonneg (mul_nonneg rho_pos.le (h.nonneg i)) (h.stay_pos i).le

theorem Round.factor_le (h : Round D w p) (i : I) :
    factor D w p i ≤ (ρ^3)⁻¹ * w i := by
  apply le_trans (div_le_div_of_nonneg_left (mul_nonneg rho_pos.le (h.nonneg i))
    (pow_pos rho_pos 4) (h.stay_near i).le)
  norm_num [ρ,θ,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem Round.factor_two (h : Round D w p) (i : I) :
    factor D w p i ≤ 2 * w i :=
  (h.factor_le i).trans (mul_le_mul_of_nonneg_right (by norm_num [ρ,θ]) (h.nonneg i))

theorem Round.renew_nonneg (h : Round D w p) (x : I → Bool) (i : I) :
    0 ≤ renew D w p x i := mul_nonneg (h.factor_nonneg i) (flag_nonneg _)

theorem Round.renew_le (h : Round D w p) (x : I → Bool) (i : I) :
    renew D w p x i ≤ (ρ^3)⁻¹ * w i :=
  (mul_le_of_le_one_right (h.factor_nonneg i) (flag_le_one _)).trans (h.factor_le i)

theorem Round.expected_renew (h : Round D w p) (i : I) :
    p.avg (fun x => renew D w p x i) = ρ * w i := by
  unfold renew factor
  rw [p.avg_mul]
  exact div_mul_cancel₀ _ (h.stay_pos i).ne'

end Papers.Paper01.Rounds
