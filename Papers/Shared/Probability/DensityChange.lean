module

public import Papers.Shared.Probability.FiniteLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

variable {Ω : Type*} [Fintype Ω] {Q L x y : ℝ}

theorem Law.avg_div (p : Law Ω) (f : Ω → ℝ) (z : ℝ) :
    (p.avg fun w => f w/z) = p.avg f/z := by
  simp only [div_eq_inv_mul,p.avg_mul]

theorem one_ratio_mean (hq : 4 ≤ Q) (p : Law Ω) (f : Ω → ℝ)
    (h : p.avg f = x*(1-Q⁻¹)) :
    p.avg (fun w => f w/(Q-1)) = x/Q := by
  have hp : 0 < Q := by linarith
  have ht : 0 < Q-1 := by linarith
  rw [p.avg_div,h]
  field_simp

theorem two_ratio_mean (hq : 4 ≤ Q) (p : Law Ω) (f : Ω → ℝ)
    (h : p.avg f = x*(1-2*Q⁻¹)) :
    p.avg (fun w => f w/((Q-1)*(Q-1-1))) = x/(Q*(Q-1)) := by
  have hp : 0 < Q := by linarith
  have ht : 0 < Q-1 := by linarith
  have ht' : 0 < Q-1-1 := by linarith
  rw [p.avg_div,h]
  field_simp
  ring

theorem one_ratio_change (hq : 4 ≤ Q) (hl : 1 ≤ L)
    (hx : 0 ≤ x) (hu : x ≤ L*Q) (hy : y ≤ x) (hm : x ≤ y+L) :
    |y/(Q-1)-x/Q| ≤ 8*L^2/Q := by
  have hp : 0 < Q := by linarith
  have ht : 0 < Q-1 := by linarith
  have he : L*Q ≤ 8*L^2*(Q-1) := by
    have hh : L ≤ L^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,
      mul_le_mul_of_nonneg_left hq (sq_nonneg L),sq_nonneg L]
  rw [abs_le]
  constructor
  · field_simp
    linarith only [he,hx,mul_le_mul_of_nonneg_left hm hp.le]
  field_simp
  linarith only [he,hu,mul_le_mul_of_nonneg_left hy hp.le]

theorem two_ratio_change (hq : 4 ≤ Q)
    (hx : 0 ≤ x) (hu : x ≤ (L*Q)^2) (hy : y ≤ x) (hm : x ≤ y+2*L^2*Q) :
    |y/((Q-1)*(Q-1-1))-x/(Q*(Q-1))| ≤ 8*L^2/Q := by
  have hp : 0 < Q := by linarith
  have ht : 0 < Q-1 := by linarith
  have ht' : 0 < Q-1-1 := by linarith
  have he : 2*(L*Q)^2 ≤ 8*L^2*(Q-1)*(Q-1-1) := by
    have hh : 2*Q^2 ≤ 8*(Q-1)*(Q-1-1) := by nlinarith [sq_nonneg (Q-4)]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg L)]
  rw [abs_le]
  constructor
  · field_simp
    linarith only [he,hx,mul_le_mul_of_nonneg_left hm hp.le]
  field_simp
  linarith only [he,hu,mul_le_mul_of_nonneg_left hy hp.le]

end Papers.Shared.Draws
