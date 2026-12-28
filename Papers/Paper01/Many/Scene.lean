module

public import Papers.Paper01.Many.Cutoffs
public import Papers.Paper01.Parts.TotalDeficits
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

/-- Data of the asymmetric construction before the partial coloring.
Both sets of parts may use arbitrary eligible centers and matchings. -/
structure Scene (k n : ℕ) (ε β α ξ : ℝ) (f : Frame G ε) (g : Frame F ε) : Prop where
  range : Hierarchy k ε β α ξ
  left : Surplus f (α^2) α
  right : Surplus g (ξ^4) (ξ^3)
  card : Fintype.card V = n
  card' : Fintype.card W = n
  wide : k ≤ D G
  wide' : k ≤ D F
  either : k = D G ∨ k = D F
  lower : D G * D F ≤ n+1
  upper : (n:ℝ) ≤ (1+2*delta (k-1))*width G*width F
  low : averageDeficit G ≤ delta (k-1)
  high : 3*β^8 ≤ averageDeficit F

theorem choose_scene (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (h : Hierarchy (s G F) ε β α ξ)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n)
    (h₁ : D G * D F ≤ n+1)
    (h₂ : (n:ℝ) ≤ (1 + 2 * delta (d G F)) * ↑(D G * D F))
    (hg : averageDeficit G ≤ delta (d G F)) (hf : 3*β^8 ≤ averageDeficit F) :
    ∃ f g, Scene (G := G) (F := F) (s G F) n ε β α ξ f g := by
  obtain ⟨Z,hZ⟩ := h.scale_left.decompose G
  obtain ⟨Z',hZ'⟩ := h.scale_right.decompose F
  obtain ⟨f,_,hu⟩ := hZ.surplus h.scale_left h.left_limit.1 h.left_limit.2
  obtain ⟨g,_,hv⟩ := hZ'.surplus h.scale_right h.right_limit.1 h.right_limit.2
  refine ⟨f,g,h,hu,hv,hn,hn',min_le_left ..,min_le_right ..,min_choice ..,h₁,?_,?_,hf⟩
  · rw [s_eq_d_add_one,Nat.add_sub_cancel,width,width,mul_assoc,← Nat.cast_mul]
    exact h₂
  rwa [s_eq_d_add_one,Nat.add_sub_cancel]

theorem Scene.real_width (h : Scene k n ε β α ξ f g) : (k:ℝ) ≤ width G :=
  Nat.cast_le.mpr h.wide

theorem Scene.real_width' (h : Scene k n ε β α ξ f g) : (k:ℝ) ≤ width F :=
  Nat.cast_le.mpr h.wide'

theorem Scene.order_pos (h : Scene k n ε β α ξ f g) : 0 < n := by
  have he := Nat.mul_le_mul h.wide h.wide'
  have hk := h.range.count
  have ho := h.lower
  nlinarith

theorem Scene.order_lo (h : Scene k n ε β α ξ f g) :
    width G * width F ≤ (n:ℝ)+1 := by
  unfold width
  exact_mod_cast h.lower

theorem Scene.order_hi (h : Scene k n ε β α ξ f g) :
    (n:ℝ) ≤ (1+α)*width G*width F := by
  have hu := h.range.slack_small
  linarith only [h.upper,mul_le_mul_of_nonneg_right hu
    (mul_nonneg (width_pos G).le (width_pos F).le)]

theorem Scene.order_le (h : Scene k n ε β α ξ f g) :
    (n:ℝ) ≤ 2 * width G * width F := by
  linarith only [h.order_hi,mul_le_mul_of_nonneg_right h.range.alpha_one
    (mul_nonneg (width_pos G).le (width_pos F).le)]

theorem Scene.space (h : Scene k n ε β α ξ f g) :
    width G * width F ≤ 2 * (n:ℝ) := by
  linarith only [h.order_lo,Nat.one_le_cast (α := ℝ) |>.mpr h.order_pos]

theorem Scene.small_outside (h : Scene k n ε β α ξ f g) :
    (f.free.card:ℝ) ≤ α*n := by
  have ho := (h.left.centers.decomposition h.range.scale_left).remaining
  rw [h.card] at ho
  apply ho.trans
  rw [div_le_iff₀ (pow_pos h.range.alpha 2)]
  have hc := h.low.trans (h.range.close.trans
    (pow_le_pow_of_le_one h.range.alpha.le h.range.alpha_one (by decide : 3 ≤ 4)))
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

end Papers.Paper01.Many
