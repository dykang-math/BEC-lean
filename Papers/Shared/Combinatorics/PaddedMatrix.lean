module

public import Papers.Shared.Combinatorics.MatrixMargins
public import Papers.Shared.Combinatorics.RoundingIntegers

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {r : I → ℕ} {c : J → ℕ} {w b : I → J → ℝ}
  {x : I → ℝ} {y : J → ℝ} {R : ℕ}

/-- Padding imposes integer margins, without changing the mass of the central rectangle. -/
def pad (w : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : Option I → Option J → ℝ
  | some i, some j => w i j
  | some i, none => slack (x i)
  | none, some j => slack (y j)
  | none, none => 0

def paddedBudget (b : I → J → ℝ) : Option I → Option J → ℝ
  | some i, some j => b i j
  | _, _ => 0

def paddedMargin (x : I → ℝ) (y : J → ℝ) (R : ℕ) : Option I → ℕ
  | some i => ⌈x i⌉₊
  | none => (∑ j, ⌈y j⌉₊)-R

structure Fractional (x : I → ℝ) (y : J → ℝ) (R : ℕ) (w b : I → J → ℝ) : Prop where
  rows : ∀ i, ∑ j, w i j = x i
  cols : ∀ j, ∑ i, w i j = y j
  left : ∑ i, x i = (R : ℝ)
  right : ∑ j, y j = (R : ℝ)
  nonneg : ∀ i j, 0 ≤ w i j
  budget : ∀ i j, 0 ≤ b i j
  bound : ∀ i j, w i j ≤ 1 + b i j
  small : ∑ i, ∑ j, b i j < 1

theorem Fractional.row_nonneg (h : Fractional x y R w b) (i : I) : 0 ≤ x i :=
  (Finset.sum_nonneg fun j _ => h.nonneg i j).trans_eq (h.rows i)

theorem Fractional.col_nonneg (h : Fractional x y R w b) (j : J) : 0 ≤ y j :=
  (Finset.sum_nonneg fun i _ => h.nonneg i j).trans_eq (h.cols j)

theorem Fractional.pad_row (h : Fractional x y R w b) (i : Option I) :
    ∑ j, pad w x y i j = (paddedMargin x y R i : ℝ) := by
  rw [Fintype.sum_option]
  cases i with
  | none => simpa only [pad,paddedMargin,zero_add] using slack_sum h.right
  | some i => simp only [pad,paddedMargin,h.rows,slack,sub_add_cancel]

theorem Fractional.pad_col (h : Fractional x y R w b) (j : Option J) :
    ∑ i, pad w x y i j = (paddedMargin y x R j : ℝ) := by
  rw [Fintype.sum_option]
  cases j with
  | none => simpa only [pad,paddedMargin,zero_add] using slack_sum h.left
  | some j => simp only [pad,paddedMargin,h.cols,slack,sub_add_cancel]

theorem Fractional.integral (h : Fractional x y R w b) :
    ∃ A : Finset (Option I × Option J), (∀ e ∈ A, 0 < pad w x y e.1 e.2) ∧
      (∀ i, row A i = paddedMargin x y R i) ∧ ∀ j, col A j = paddedMargin y x R j := by
  apply matrix_selection (pad w x y) (paddedBudget b) _ _ _ _ h.pad_row h.pad_col
  · rintro (_|i) (_|j)
    · exact le_rfl
    · exact slack_nonneg _
    · exact slack_nonneg _
    exact h.nonneg _ _
  · rintro (_|i) (_|j) <;> first | exact le_rfl | exact h.budget _ _
  · rintro (_|i) (_|j)
    · simp [pad,paddedBudget]
    · simpa [pad,paddedBudget] using (slack_lt_one (h.col_nonneg j)).le
    · simpa [pad,paddedBudget] using (slack_lt_one (h.row_nonneg i)).le
    exact h.bound i j
  simpa [Fintype.sum_option,paddedBudget] using h.small

end Papers.Shared.Rounding
