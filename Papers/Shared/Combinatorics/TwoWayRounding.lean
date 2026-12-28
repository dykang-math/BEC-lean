module

public import Papers.Shared.Combinatorics.PaddedMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {r : I → ℕ} {c : J → ℕ} {w b : I → J → ℝ}
  {x : I → ℝ} {y : J → ℝ} {R : ℕ}

/-- Simultaneous two-way rounding with a prescribed total. The original array need
not be doubly stochastic, and the total allowed excess over one can be positive. -/
theorem Fractional.round (h : Fractional x y R w b) :
    ∃ A : Finset (I × J), A.card = R ∧ (∀ p ∈ A, 0 < w p.1 p.2) ∧
      (∀ i, Rounds (x i) (row A i)) ∧ ∀ j, Rounds (y j) (col A j) := by
  obtain ⟨A,ha,hr,hc⟩ := h.integral
  have hn : (none,none) ∉ A := fun he => lt_irrefl (0 : ℝ) (ha _ he)
  have ht := trim_total A hn
  simp only [hr,hc,paddedMargin] at ht
  refine ⟨trim A,?_,?_,?_,?_⟩
  · have hh := ceiling_total h.left
    omega
  · rintro ⟨i,j⟩ hp
    exact ha (some i,some j) (mem_trim.mp hp)
  · intro i
    apply rounds_of_extra (h.row_nonneg i) ((trim_row A i).symm.trans (hr (some i)))
    exact fun hp => ha (some i,none) hp
  intro j
  apply rounds_of_extra (h.col_nonneg j) ((trim_col A j).symm.trans (hc (some j)))
  exact fun hp => ha (none,some j) hp

/-- The product table works even if the bound on the product of two margins
is off by one. No strict inequality on this product is needed. -/
theorem product_matrix (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hr : 0 < R) (hl : ∑ i, x i = (R : ℝ)) (hd : ∑ j, y j = (R : ℝ))
    (hu : ∀ i j, x i * y j ≤ (R : ℝ)+1) :
    Fractional x y R (fun i j => x i*y j/R) (fun i j => (x i*y j/R)/(R+1:ℝ)) := by
  have hp : (0 : ℝ) < R := Nat.cast_pos.mpr hr
  have hs (i) : ∑ j, x i*y j/R = x i := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hd,mul_assoc,
      mul_inv_cancel₀ hp.ne',mul_one]
  refine ⟨hs,?_,hl,hd,?_,?_,?_,?_⟩
  · intro j
    simp only [div_eq_mul_inv,← Finset.sum_mul,hl]
    rw [mul_comm (R:ℝ),mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  · exact fun i j => div_nonneg (mul_nonneg (hx i) (hy j)) hp.le
  · exact fun i j => div_nonneg (div_nonneg (mul_nonneg (hx i) (hy j)) hp.le)
      (by positivity)
  · intro i j
    have hh := hu i j
    have he := div_mul_cancel₀ (x i*y j) hp.ne'
    have hv := div_mul_cancel₀ (x i*y j/R) (show (R:ℝ)+1 ≠ 0 by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < R+1 by positivity)
    linarith only [hh,he,hv]
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hl,hd]
  rw [mul_assoc (R:ℝ),mul_inv_cancel₀ hp.ne',mul_one,← div_eq_mul_inv,
    div_lt_iff₀ (by positivity : (0:ℝ)<R+1)]
  linarith

end Papers.Shared.Rounding
