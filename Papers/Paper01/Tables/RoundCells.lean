module

public import Papers.Paper01.Tables.ClassMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic

@[expose] public section

noncomputable section

namespace Papers.Paper01.Tables

open scoped Classical
open Papers.Shared.Rounding
variable {I J : Type*} [Fintype I] [Fintype J] {D A R M N n : ℕ}
  {f : I → ℕ} {g : J → ℕ} {v : I → ℝ} {u : J → ℝ}

/-- The only possible overrun is paid for by strict integrality in the cut criterion. -/
theorem margin_product (hr : 0 < R) (hd : D*A ≤ R+M+N+1)
    (hv : Profile D R N f v) (hu : Profile A R M g u) (i : I) (j : J) :
    margin D f v i * margin A g u j ≤ (R : ℝ) + 1 := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  apply (mul_le_mul (hv.bound i) (hu.bound j) (hu.feasible j)
    ((hv.feasible i).trans (hv.bound i))).trans
  rw [div_mul_div_comm,div_le_iff₀ (by positivity : (0 : ℝ) < (R+N:ℝ)*(R+M:ℝ))]
  have hh : (D:ℝ)*A ≤ R+(M:ℝ)+N+1 := by exact_mod_cast hd
  have he : 0 ≤ ((M:ℝ)+N)*R + M*(N:ℝ)*(R+1) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (R:ℝ)),he]

/-- An open cell is an element of the finset, so it contributes at most one unit. -/
def RoundedTable (D A R M N : ℕ) (f : I → ℕ) (g : J → ℕ) (v : I → ℝ) (u : J → ℝ) :=
  ∃ O : Finset (I × J), ∃ t : I → ℕ, ∃ t' : J → ℕ,
    O.card = R ∧ Realized D N f v (row O) t ∧ Realized A M g u (col O) t'

theorem round_table (hr : 0 < R) (hd : D*A ≤ R+M+N+1)
    (hv : Profile D R N f v) (hu : Profile A R M g u) :
    RoundedTable D A R M N f g v u := by
  obtain ⟨O,hO,_,ho,hc⟩ := (product_matrix hv.feasible hu.feasible hr hv.sum hu.sum
    (margin_product hr hd hv hu)).round
  obtain ⟨t,ht⟩ := hv.read ho ((row_total O).trans hO)
  obtain ⟨t',ht'⟩ := hu.read hc ((col_total O).trans hO)
  exact ⟨O,t,t',hO,ht,ht'⟩

end Papers.Paper01.Tables
