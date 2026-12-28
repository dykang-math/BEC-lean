module

public import Papers.Paper01.Many.Scene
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

/-- Lower bound on covered vertices from the minimum size per part. -/
theorem covered (h : Candidates f γ a) (s : Scale ε γ) :
    (1-a)*f.Z.card*width G + f.free.card ≤ Fintype.card V := by
  have hc := Finset.sum_le_sum (s := f.Z) (fun z hz => show
      (1-a)*width G ≤ ((cluster G ε z).card:ℝ) by
    linarith only [(abs_le.mp (h.size z hz)).1])
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at hc
  rw [← h.cluster_total s,Nat.cast_add]
  linarith only [hc]

theorem pair_total (h : Candidates f γ a) (s : Scale ε γ) :
    (Fintype.card f.Node:ℝ) ≤ f.free.card + a * f.Z.card * width G := by
  have hc := Finset.sum_le_sum (s := f.Z) (fun z hz => h.count z hz)
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at hc
  rw [h.node_total s,Nat.cast_add]
  linarith only [hc]

theorem seats (h : Candidates f γ a) (s : Scale ε γ) (he : f.fits) :
    Fintype.card V ≤ Fintype.card f.Node + f.Z.card * D G := by
  have hb := h.total_shortfall s he
  rw [Fintype.card_coe] at hb
  omega

theorem Scene.rows_hi (h : Scene k n ε β α ξ f g) :
    (f.Z.card:ℝ) ≤ (1+4*α)*width F := by
  have hc := covered h.left.toCandidates h.range.scale_left
  rw [h.card] at hc
  have hr : 1 - α > 0 := by linarith only [h.range.alpha_small]
  apply le_of_mul_le_mul_right _ (width_pos G)
  apply le_of_mul_le_mul_left _ hr
  have ha : (1+α) ≤ (1-α)*(1+4*α) := by
    linarith only [h.range.alpha,mul_le_mul_of_nonneg_right h.range.alpha_small h.range.alpha.le]
  linarith only [hc,h.order_hi,Nat.cast_nonneg (α := ℝ) f.free.card,
    mul_le_mul_of_nonneg_right ha (mul_pos (width_pos G) (width_pos F)).le]

theorem Scene.rows_bound (h : Scene k n ε β α ξ f g) :
    (f.Z.card:ℝ) ≤ 2 * width F := by
  linarith only [h.rows_hi,width_pos F,
    mul_le_mul_of_nonneg_right h.range.alpha_small (width_pos F).le]

theorem Scene.units_left (h : Scene k n ε β α ξ f g) :
    (Fintype.card f.Node:ℝ) ≤ 4 * α * width G * width F := by
  linarith only [pair_total h.left.toCandidates h.range.scale_left,
    h.small_outside,mul_le_mul_of_nonneg_left h.order_le h.range.alpha.le,
    mul_le_mul_of_nonneg_left h.rows_bound (mul_pos h.range.alpha (width_pos G)).le]

theorem Scene.units_floor (h : Scene k n ε β α ξ f g) :
    D F * D G ≤ Fintype.card f.Node + f.Z.card * D G + 1 := by
  rw [Nat.mul_comm]
  have ha := seats h.left.toCandidates h.range.scale_left h.left.fits
  rw [h.card] at ha
  exact h.lower.trans (Nat.add_le_add_right ha _)

theorem Scene.rows_lo (h : Scene k n ε β α ξ f g) :
    (1-5*α)*width F ≤ (f.Z.card:ℝ) := by
  have hc := (Nat.cast_le (α := ℝ)).mpr h.units_floor
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,← width,← width] at hc
  have hd : 1 ≤ width G := by rw [width_eq]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (width_pos G)
  linarith only [hc,h.units_left,hd,
    mul_le_mul_of_nonneg_right (h.range.room h.real_width') (width_pos G).le]

theorem Scene.rows_half (h : Scene k n ε β α ξ f g) :
    width F ≤ 2 * (f.Z.card:ℝ) := by
  linarith only [h.rows_lo,width_pos F,
    mul_le_mul_of_nonneg_right h.range.alpha_small (width_pos F).le]

theorem Scene.rows_pos (h : Scene k n ε β α ξ f g) : 0 < f.Z.card := by
  exact (Nat.cast_pos (α := ℝ)).mp (by linarith only [h.rows_half,width_pos F])

end Papers.Paper01.Many
