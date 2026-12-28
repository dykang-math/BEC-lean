module

public import Papers.Paper01.Many.GoodOutside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

/-- The number of columns can be zero. -/
def gap (_f : Frame G ε) (g : Frame F ε) : ℕ := D G - g.Z.card

theorem Hierarchy.spare (h : Hierarchy k ε β α ξ) :
    (1-2*β^8)*(1+α) ≤ (1-ξ^3)*(1-β^8/2) := by
  have hp := pow_pos h.beta 8
  have hl := pow_pos h.xi 3
  linarith only [h.middle_sep (by decide : 8 ≤ 100),h.alpha_xi,h.xi,
    pow_le_of_le_one h.xi.le h.xi_one (by decide : 3 ≠ 0),
    mul_pos hp h.alpha,mul_pos hp hl]

theorem Scene.column_estimate (h : Scene k n ε β α ξ f g) :
    (g.Z.card:ℝ) ≤ (1-β^8/2)*width G := by
  have hc := covered h.right.toCandidates h.range.scale_right
  rw [h.card'] at hc
  have he : 0 < 1-ξ^3 := by
    linarith only [h.range.xi_small,pow_le_of_le_one h.range.xi.le h.range.xi_one (by decide : 3 ≠ 0)]
  have hb : 0 ≤ 1-2*β^8 := by
    linarith only [h.range.tiny,pow_le_of_le_one h.range.beta.le h.range.beta_one (by decide : 8 ≠ 0)]
  apply le_of_mul_le_mul_right _ (width_pos F)
  apply le_of_mul_le_mul_left _ he
  linarith only [hc,h.many_free,mul_le_mul_of_nonneg_left h.order_hi hb,
    mul_le_mul_of_nonneg_right h.range.spare (mul_pos (width_pos G) (width_pos F)).le]

theorem Scene.columns_lt (h : Scene k n ε β α ξ f g) : g.Z.card < D G := by
  apply (Nat.cast_lt (α := ℝ)).mp
  change (g.Z.card:ℝ) < width G
  linarith only [h.column_estimate,mul_pos (pow_pos h.range.beta 8) (width_pos G)]

theorem Scene.gap_eq (h : Scene k n ε β α ξ f g) :
    (gap f g:ℝ) = width G - g.Z.card := Nat.cast_sub h.columns_lt.le

theorem Scene.gap_lo (h : Scene k n ε β α ξ f g) :
    β^8 * width G/2 ≤ (gap f g:ℝ) := by
  rw [h.gap_eq]
  linarith only [h.column_estimate]

theorem Scene.units_right (h : Scene k n ε β α ξ f g) :
    Fintype.card g.Node ≤ n := (h.right.nodes_le h.range.scale_right).trans_eq h.card'

theorem Scene.nodes_free (h : Scene k n ε β α ξ f g) :
    g.free.card ≤ Fintype.card g.Node := by
  rw [h.right.node_total h.range.scale_right]
  exact Nat.le_add_right _ _

theorem Scene.units_large (h : Scene k n ε β α ξ f g) :
    2*β^8*n ≤ (Fintype.card g.Node:ℝ) :=
  h.many_free.trans (Nat.cast_le.mpr h.nodes_free)

theorem Scene.units_pos (h : Scene k n ε β α ξ f g) : 0 < Fintype.card g.Node := by
  have hp := pow_pos h.range.beta 8
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.order_pos
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h.units_large)

theorem Scene.units_area (h : Scene k n ε β α ξ f g) :
    β^8 * width G * width F ≤ (Fintype.card g.Node:ℝ) := by
  linarith only [h.units_large,mul_le_mul_of_nonneg_left h.space (pow_pos h.range.beta 8).le]

theorem Scene.units_gap (h : Scene k n ε β α ξ f g) :
    gap f g * D F ≤ Fintype.card g.Node + 1 := by
  have ha := seats h.right.toCandidates h.range.scale_right h.right.fits
  rw [h.card'] at ha
  have hh := h.lower
  rw [gap,Nat.sub_mul]
  omega

theorem Scene.pair_budget (h : Scene k n ε β α ξ f g) :
    (Fintype.card g.Node:ℝ) ≤ g.free.card + 2*ξ^3*n := by
  have hc := h.right.center_count h.range.scale_right
  rw [h.card'] at hc
  linarith only [pair_total h.right.toCandidates h.range.scale_right,
    mul_le_mul_of_nonneg_left hc (pow_pos h.range.xi 3).le]

end Papers.Paper01.Many
