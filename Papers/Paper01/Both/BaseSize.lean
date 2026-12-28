module

public import Papers.Paper01.Both.Dimensions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


/-- Initial common size before absorbing the excess in exceptional rows. -/
def baseSize (n : ℕ) (f : Frame G ε) (g : Frame F ε) : ℝ :=
  width G * Fintype.card g.Node / ((n:ℝ) - Fintype.card f.Node)

theorem Board.den_pos (h : Board k n ε β f g) :
    0 < (n:ℝ) - Fintype.card f.Node := by
  have ha := h.remaining
  exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))

theorem Board.base_nonneg (h : Board k n ε β f g) : 0 ≤ baseSize n f g :=
  div_nonneg (mul_nonneg (width_pos G).le (Nat.cast_nonneg _)) h.den_pos.le

theorem Board.base_eq (h : Board k n ε β f g) :
    baseSize n f g * (n - (Fintype.card f.Node:ℝ)) = width G * Fintype.card g.Node :=
  div_mul_cancel₀ _ h.den_pos.ne'

theorem Board.base_total (h : Board k n ε β f g) :
    (Fintype.card ↥f.Z:ℝ) * baseSize n f g - Fintype.card g.Node =
      baseSize n f g / width G * ∑ i, (f.shortfall i:ℝ) := by
  apply mul_right_cancel₀ (width_pos G).ne'
  rw [mul_right_comm (_ / _),div_mul_cancel₀ _ (width_pos G).ne']
  linarith only [h.base_eq,congrArg (fun w => baseSize n f g * w) h.balance_real]

theorem Board.base_limit (h : Board k n ε β f g) :
    (Fintype.card ↥f.Z:ℝ) * baseSize n f g ≤ 2 * Fintype.card g.Node := by
  unfold baseSize
  rw [← mul_div_assoc,div_le_iff₀ h.den_pos]
  have ha : Fintype.card ↥f.Z * width G ≤ 2 * (n - (Fintype.card f.Node:ℝ)) := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith only [h.balance_real,h.gaps,h.units,hn,
      mul_le_mul_of_nonneg_right h.range.rate_le hn]
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (Fintype.card g.Node))]

theorem Board.gap_small (h : Board k n ε β f g) (i : ↥f.Z) :
    (f.shortfall i:ℝ) ≤ width G / 16 := by
  have he := (h.range.spread.trans
    (pow_le_of_le_one h.range.pos.le h.range.one (by decide))).trans h.range.small
  linarith only [h.first.shortfall_le h.first.fits i,width_pos G,
    mul_le_mul_of_nonneg_right he (width_pos G).le]

theorem Board.size_small (h : Board k n ε β f g) {l : ℝ}
    (ht : Fintype.card ↥f.Z*l ≤ 2 * Fintype.card g.Node) :
    l ≤ width G / 16 := by
  apply le_of_mul_le_mul_left _ h.count_pos
  linarith only [ht,h.swap.units,mul_le_mul_of_nonneg_left h.space h.range.rate_pos.le,
    mul_le_mul_of_nonneg_right h.range.rate_le (mul_nonneg h.count_pos.le (width_pos G).le),
    mul_pos h.count_pos (width_pos G)]

end Papers.Paper01.Both
