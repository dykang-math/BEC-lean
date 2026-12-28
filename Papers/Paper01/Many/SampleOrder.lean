module

public import Papers.Paper01.Many.SampleQuota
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

structure Order (ξ : ℝ) (f : Frame G ε) (g : Frame F ε) (l : ℕ) : Prop where
  fits : l ≤ Fintype.card f.Node
  parity : l ≠ 2*quota ξ f g
  lower : share ξ f g * Fintype.card f.Node ≤ (l:ℝ)
  upper : (l:ℝ) ≤ share ξ f g * Fintype.card f.Node+2

theorem Scene.choose_order (h : Scene k n ε β α ξ f g) :
    ∃ l, Order ξ f g l := by
  let M := Fintype.card f.Node
  let p := share ξ f g
  let K := quota ξ f g
  have hp : 0 < p := h.share_pos
  have hu : p < 1 := h.share_lt
  have he : p*width G = K := share_mul
  have ha := Nat.le_ceil (p*M)
  have hb := Nat.ceil_lt_add_one (mul_nonneg hp.le (Nat.cast_nonneg M))
  by_cases ht : ⌈p*M⌉₊ = 2*K
  · refine ⟨⌈p*M⌉₊+1,?_,by omega,?_,?_⟩
    · have h₀ : (1:ℝ) ≤ K := Nat.one_le_cast.mpr h.quota_pos
      have h₁ : width G < (M:ℝ) := by
        apply lt_of_mul_lt_mul_left _ hp.le
        rw [ht,Nat.cast_mul,Nat.cast_ofNat] at hb
        linarith only [he,hb,h₀]
      have h₂ : (K:ℝ)+1 ≤ width G := by
        rw [← Nat.cast_one,← Nat.cast_add]
        exact Nat.cast_le.mpr h.quota_lt
      have h₃ : (⌈p*M⌉₊:ℝ) < M := by
        linarith only [hb,h₂,he,mul_pos (sub_pos.mpr hu) (sub_pos.mpr h₁)]
      exact Nat.cast_lt.mp h₃
    · change p*M ≤ _
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ha]
    · change _ ≤ p*M+2
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hb]
  exact ⟨⌈p*M⌉₊,Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg M) hu.le),
    ht,ha,by change _ ≤ p*M+2; linarith only [hb]⟩

variable {l : ℕ}

theorem Scene.total_lower (h : Scene k n ε β α ξ f g) (hl : Order ξ f g l) :
    D F * quota ξ f g ≤ l + f.Z.card*quota ξ f g := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr h.units_floor
  push_cast at ht
  change (D F:ℝ) * width G ≤ Fintype.card f.Node + f.Z.card * width G + 1 at ht
  have hu : D F * quota ξ f g < l + f.Z.card*quota ξ f g + 1 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    rw [← share_mul]
    linarith only [h.share_lt,hl.lower,mul_le_mul_of_nonneg_left ht h.share_pos.le]
  exact Nat.lt_succ_iff.mp hu

theorem Scene.total_upper (h : Scene k n ε β α ξ f g) (hl : Order ξ f g l) :
    (l:ℝ) ≤ 4*α*width F*quota ξ f g + 2 := by
  rw [← share_mul]
  linarith only [hl.upper,mul_le_mul_of_nonneg_left h.units_left h.share_pos.le]

end Papers.Paper01.Many
