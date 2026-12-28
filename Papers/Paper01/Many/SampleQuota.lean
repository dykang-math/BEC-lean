module

public import Papers.Paper01.Many.SampleErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Papers.Shared.PermutationStats

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

def quota (ξ : ℝ) (_f : Frame G ε) (g : Frame F ε) :=
  max g.Z.card ⌈ξ^30*width G⌉₊

def share (ξ : ℝ) (f : Frame G ε) (g : Frame F ε) : ℝ :=
  quota ξ f g / width G

theorem Scene.floor_product (h : Scene k n ε β α ξ f g) :
    1 ≤ ξ^60*(k:ℝ) := by
  have ht : α^10 ≤ ξ^60 := by
    linarith only [h.range.lower_sep (by decide : 60 ≤ 30000),h.range.alpha,
      pow_le_of_le_one h.range.alpha.le h.range.alpha_one (by decide : 10 ≠ 0)]
  linarith only [h.range.big,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) k)]

theorem Scene.quota_lower (h : Scene k n ε β α ξ f g) :
    Real.sqrt k ≤ (quota ξ f g:ℝ) := by
  apply le_trans (b := ξ^30*k)
  · rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (pow_pos h.range.xi _).le (Nat.cast_nonneg _),?_⟩
    rw [mul_pow,← pow_mul,show 30*2 = 60 from rfl]
    linarith only [mul_le_mul_of_nonneg_right h.floor_product (Nat.cast_nonneg (α := ℝ) k)]
  apply le_trans (mul_le_mul_of_nonneg_left h.real_width (pow_pos h.range.xi 30).le)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

theorem Scene.quota_lt (h : Scene k n ε β α ξ f g) :
    quota ξ f g < D G := by
  apply max_lt h.columns_lt
  apply (Nat.cast_lt (α := ℝ)).mp
  have hp : ξ^30 ≤ 1/2 := (pow_le_of_le_one h.range.xi.le h.range.xi_one
    (by decide : 30 ≠ 0)).trans (h.range.xi_small.trans (by norm_num))
  have hd := h.range.room h.real_width
  apply lt_of_lt_of_le (Nat.ceil_lt_add_one (mul_pos (pow_pos h.range.xi _) (width_pos G)).le)
  change _ ≤ width G
  linarith only [hd,mul_le_mul_of_nonneg_right hp (width_pos G).le,
    mul_le_mul_of_nonneg_right h.range.alpha_one (width_pos G).le]

omit [Fintype W] in
theorem share_lower : ξ^30 ≤ share ξ f g := by
  apply (le_div_iff₀ (width_pos G)).mpr
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

theorem Scene.share_pos (h : Scene k n ε β α ξ f g) : 0 < share ξ f g :=
  (pow_pos h.range.xi 30).trans_le (share_lower (f := f) (g := g))

theorem Scene.share_lt (h : Scene k n ε β α ξ f g) : share ξ f g < 1 :=
  (div_lt_one (width_pos G)).mpr (Nat.cast_lt.mpr h.quota_lt)

omit [Fintype W] in
theorem share_mul : share ξ f g * width G = (quota ξ f g:ℝ) :=
  div_mul_cancel₀ _ (width_pos G).ne'

theorem Scene.quota_pos (h : Scene k n ε β α ξ f g) : 0 < quota ξ f g :=
  Nat.cast_pos.mp ((mul_pos h.share_pos (width_pos G)).trans_eq share_mul)

theorem Scene.share_error (h : Scene k n ε β α ξ f g) (a : Accuracy k α ξ ζ) :
    ∃ η, SampleRange (width G) η ∧ 4*η*width G ≤ ζ*quota ξ f g ∧
      8*η*width G^2 ≤ ζ*(quota ξ f g:ℝ)^2 ∧ 1 ≤ ζ*quota ξ f g := by
  obtain ⟨η,b,hb⟩ := a.choose _ h.real_width
  have hx : 4*η*width G ≤ ζ*quota ξ f g := by
    rw [← share_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (width_pos G).le
    linarith only [hb,b.pos,mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one h.range.xi.le h.range.xi_one (by decide : 30 ≤ 60)).trans
        (share_lower (f := f) (g := g))) a.pos.le]
  refine ⟨η,b,hx,?_,?_⟩
  · rw [← share_mul,mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ a.pos.le)
    rw [show 60 = 30*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (pow_pos h.range.xi _).le (share_lower (f := f) (g := g)) 2
  · linarith only [hx,b.observations,Nat.cast_nonneg (α := ℝ) (momentOrder η)]

end Papers.Paper01.Many
