module

public import Papers.Paper01.Both.Board
import Mathlib.Tactic.Linarith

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

theorem Board.real_width (h : Board k n ε β f g) : (k:ℝ) ≤ width G :=
  Nat.cast_le.mpr h.wide

theorem Board.order_hi (h : Board k n ε β f g) :
    (n:ℝ) ≤ width G * width F + 2 * errorRate β * (width G * width F) := by
  linarith only [h.upper,mul_le_mul_of_nonneg_right h.range.slack_le
    (mul_nonneg (width_pos G).le (width_pos F).le)]

theorem Board.order_lo (h : Board k n ε β f g) :
    width G * width F - errorRate β * (width G * width F) ≤ n := by
  have hh := h.range.sized h.real_width
  have ht : width G * width F ≤ (n:ℝ)+1 := by
    unfold width
    exact_mod_cast h.lower
  linarith only [ht,hh,mul_le_mul_of_nonneg_left (show 1 ≤ width F by rw [width_eq]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    (mul_nonneg h.range.rate_pos.le (width_pos G).le)]

theorem Board.order_le (h : Board k n ε β f g) : (n:ℝ) ≤ 2*(width G*width F) := by
  have hp := mul_nonneg (width_pos G).le (width_pos F).le
  linarith only [h.order_hi,hp,mul_le_mul_of_nonneg_right h.range.rate_le hp]

theorem Board.dimensions (h : Board k n ε β f g) :
    (1-4*errorRate β) * width F ≤ (Fintype.card ↥f.Z : ℝ) ∧
    (Fintype.card ↥f.Z : ℝ) ≤ (1+4*errorRate β) * width F := by
  have hz := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Nat.cast_nonneg (α := ℝ) (f.shortfall i))
  have hh := mul_le_mul_of_nonneg_left h.order_le h.range.rate_pos.le
  constructor
  · apply le_of_mul_le_mul_right _ (width_pos G)
    linarith only [h.balance_real,h.units,h.order_lo,hh,hz,Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg h.range.rate_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_mul_le_mul_right _ (width_pos G)
  linarith only [h.balance_real,h.order_hi,h.gaps,hh,Nat.cast_nonneg (α := ℝ) (Fintype.card f.Node)]

theorem Board.half (h : Board k n ε β f g) :
    width F ≤ 2*(Fintype.card ↥f.Z : ℝ) := by
  linarith only [h.dimensions.1,mul_le_mul_of_nonneg_right h.range.rate_le (width_pos F).le,
    width_pos F]

theorem Board.few (h : Board k n ε β f g) :
    (Fintype.card ↥f.Z : ℝ) ≤ 2*width F := by
  linarith only [h.dimensions.2,mul_le_mul_of_nonneg_right h.range.rate_le (width_pos F).le,
    width_pos F]

theorem Board.colors (h : Board k n ε β f g) :
    Real.sqrt k ≤ (Fintype.card ↥f.Z : ℝ) := by
  have hh : (64:ℝ) ≤ k := by exact_mod_cast h.range.count
  have hk := h.swap.real_width.trans h.half
  apply (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩)
  linarith only [hh,hk,sq_nonneg ((Fintype.card ↥f.Z:ℝ) - 2)]

theorem Board.enough (h : Board k n ε β f g) :
    5000 ≤ errorRate β * Fintype.card ↥f.Z := by
  linarith only [h.range.sized h.swap.real_width,mul_le_mul_of_nonneg_left h.half
    h.range.rate_pos.le]

theorem Board.count_pos (h : Board k n ε β f g) :
    0 < (Fintype.card ↥f.Z : ℝ) := by linarith only [h.half,width_pos F]

theorem Board.space (h : Board k n ε β f g) :
    (n:ℝ) ≤ 2 * Fintype.card ↥f.Z * width G := by
  have hz := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Nat.cast_nonneg (α := ℝ) (f.shortfall i))
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith only [h.balance_real,h.units,hz,hn,mul_le_mul_of_nonneg_right h.range.rate_le hn]

theorem Board.area (h : Board k n ε β f g) :
    (n:ℝ) ≤ 4 * Fintype.card ↥f.Z * Fintype.card ↥g.Z := by
  linarith only [h.space,mul_le_mul_of_nonneg_left h.swap.half h.count_pos.le]

end Papers.Paper01.Both
