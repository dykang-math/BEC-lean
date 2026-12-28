module

public import Papers.Paper01.KimLiu.QuotaAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The reduced graph has k clusters and at most m nonneighbors per
    cluster. Its reciprocal missing fraction is close to d+1. -/
structure ClusterRange (d k m : ℕ) (δ : ℝ) : Prop where
  degree : 0 < d
  pos : 0 < m
  upper : k ≤ (d+1)*m
  rate : 0 < δ
  small : δ ≤ 1/2
  lower : ((d:ℝ)+1)*m ≤ k + δ*m

def quotaBonus (d : ℕ) := 1/(2*((d:ℝ)+1)^2)

open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

variable {v z : ℝ}

theorem quotaBonus_pos (d : ℕ) : 0 < quotaBonus d := by unfold quotaBonus;positivity

theorem ClusterRange.room (c : ClusterRange d k m δ) :
    (d:ℝ)*m + m/2 ≤ k := by
  linarith only [c.lower,mul_le_mul_of_nonneg_right c.small (Nat.cast_nonneg (α:=ℝ) m)]

theorem ClusterRange.large (c : ClusterRange d k m δ) : d*m < k := by
  have h₀ : 0 < (m:ℝ) := by exact_mod_cast c.pos
  exact_mod_cast (show (d:ℝ)*m < k by linarith only [c.room,h₀])

theorem ClusterRange.scale (c : ClusterRange d k m δ) :
    quotaBonus d * (2*((d:ℝ)+1)) * k ≤ m := by
  have ht : (k:ℝ) ≤ (d+1:ℝ)*m := by exact_mod_cast c.upper
  unfold quotaBonus
  field_simp
  linarith

theorem ClusterRange.units (c : ClusterRange d k m δ) (ht : t ≤ d*m)
    (hz : z = max (t:ℝ) m / k) :
    z ≤ 1 ∧ (t:ℝ)/k ≤ z ∧ 2*((d:ℝ)+1)*z ≥ 2 ∧ (t:ℝ)/k + quotaBonus d ≤ 1 := by
  have h := c.large
  have h₁ := Nat.le_mul_of_pos_left m c.degree
  have hk : 0 < k := by omega
  have hm : (m:ℝ) ≤ max (t:ℝ) m := le_max_right _ _
  have hh : max (t:ℝ) m ≤ k := max_le (by exact_mod_cast (ht.trans h.le))
    (by exact_mod_cast (h₁.trans h.le))
  rw [hz]
  refine ⟨(div_le_one (by positivity : 0 < (k:ℝ))).mpr hh,
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity),?_,?_⟩
  · rw [← mul_div_assoc,ge_iff_le,le_div_iff₀ (by positivity)]
    have ht : (k:ℝ) ≤ (d+1:ℝ)*m := by exact_mod_cast c.upper
    linarith only [ht,mul_le_mul_of_nonneg_left hm (show 0 ≤ (d:ℝ)+1 by positivity)]
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have h₂ : (t:ℝ) ≤ d*(m:ℝ) := by exact_mod_cast ht
  linarith only [h₂,c.room,c.scale,
    mul_nonneg (mul_nonneg (quotaBonus_pos d).le (Nat.cast_nonneg (α:=ℝ) d))
      (Nat.cast_nonneg (α:=ℝ) k)]

theorem ClusterRange.share (c : ClusterRange d k m δ) (ht : t ≤ d*m)
    (hq : 0 < q) (hs : q+h ≤ d+1) (hz : z = max (t:ℝ) m / k)
    (he : v = 1 ∨ z * k ≤ (q:ℝ)*m*v + (h:ℝ)*m*z) :
    (t:ℝ)/k - δ ≤ v ∧ (q+h ≤ d → (t:ℝ)/k + quotaBonus d ≤ v) := by
  obtain ⟨hu,hz',hl,hb⟩ := c.units ht hz
  rcases he with rfl|he
  · exact ⟨by linarith [c.rate],fun _ => hb⟩
  have hmp := c.pos
  have hz₀ := (show 0 ≤ (t:ℝ)/k by positivity).trans hz'
  have hq₀ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : (q:ℝ)+h ≤ d+1 := by exact_mod_cast hs
  have h₁ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) m)).trans c.lower) hz₀
  constructor
  · have hδ := c.rate
    apply (sub_le_sub hz' (le_refl δ)).trans
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)*m by positivity)
    linarith only [h₁,he,mul_le_mul_of_nonneg_left
      (hu.trans hq₀) (show 0 ≤ δ*m by positivity)]
  intro hh
  have h₂ : (q:ℝ)+h ≤ d := by exact_mod_cast hh
  have h₃ := mul_le_mul_of_nonneg_right c.room hz₀
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (m:ℝ)*z by positivity)
  have h₅ : q*quotaBonus d ≤ z/2 := by
    have h₆ : (q:ℝ) ≤ d+1 := by exact_mod_cast (show q ≤ d+1 by omega)
    apply le_of_mul_le_mul_left _ (show 0 < 2*((d:ℝ)+1)^2 by positivity)
    have h₇ := mul_le_mul_of_nonneg_left hl (show 0 ≤ ((d:ℝ)+1) by positivity)
    have h₈ : 2*((d:ℝ)+1)^2*quotaBonus d = 1 := by unfold quotaBonus;field_simp
    rw [mul_left_comm,h₈]
    linarith only [h₇,h₆]
  apply (add_le_add_left hz' _).trans
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)*m by positivity)
  linarith only [he,h₃,h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℝ) m)]

end Papers.Paper01.KimLiu
