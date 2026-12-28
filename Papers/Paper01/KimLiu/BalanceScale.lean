module

public import Papers.Paper01.KimLiu.BalanceBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

variable [Nonempty I] {s p a l : ℕ}

variable {J M Z F : ℕ}

/-- J controls the number of centers, M the allowed size of the
    prescribed guest, and r+1 the number of priority levels. -/
structure BalanceScale (d Z J M r : ℕ) (δ : ℝ) : Prop where
  center : 8 ≤ J
  flex : 2*Z*(d+1)^4 ≤ J
  base : 4*(d+1) ≤ M
  avoid : 2*Z*(d+1)^3 ≤ M
  pos : 0 < δ
  tiny : δ ≤ 1/16
  gain : 10*(J:ℝ)*δ < quotaBonus d
  initial : (d:ℝ)+((d:ℝ)+1)^2 ≤ δ*M
  ranks : d/((r:ℝ)+1) ≤ δ

theorem balance_scale (d Z : ℕ) :
    ∃ J M r δ, BalanceScale d Z J M r δ := by
  let J := 8 + 2*Z*(d+1)^4
  have hj : 0 < J := by unfold J;positivity
  have hq := quotaBonus_pos d
  let δ := min (1/16:ℝ) (quotaBonus d / (20*J))
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨D,hD⟩ := exists_nat_ge (((d:ℝ)+((d:ℝ)+1)^2)/δ)
  obtain ⟨r,hr⟩ := exists_nat_ge ((d:ℝ)/δ)
  let M := D+4*(d+1)+2*Z*(d+1)^3
  refine ⟨J,M,r,δ,by unfold J;omega,by unfold J;omega,by unfold M;omega,
    by unfold M;omega,hδ,min_le_left _ _,?_,?_,?_⟩
  · have h := (le_div_iff₀ (show 0 < (20:ℝ)*J by positivity)).mp
      (show δ ≤ _ from min_le_right _ _)
    linarith
  · rw [mul_comm,← div_le_iff₀ hδ]
    exact hD.trans (Nat.cast_le.mpr (show D ≤ M by unfold M;omega))
  rw [div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ hδ).mp hr,hδ]

theorem BalanceScale.center_count (b : BalanceScale d Z J M r δ)
    (hs : M*s ≤ n) (hf : n ≤ Z*F) (hz : 0 < Z) :
    s*(d+1)^3 + n/J*(d+1)^4 ≤ F := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*Z by positivity)
  have h₁ := (Nat.mul_le_mul_right s b.avoid).trans hs
  have h₂ := (Nat.mul_le_mul_right (n/J) b.flex).trans (Nat.mul_div_le n J)
  rw [mul_add,mul_left_comm _ s,mul_left_comm (2*Z) (n/J),mul_comm s,mul_comm (n/J)]
  rw [mul_assoc 2 Z F]
  omega

theorem BalanceScale.mass (b : BalanceScale d Z J M r δ) (hs : M*s ≤ n) :
    2*(s*(d+1)+n/J*2) ≤ n := by
  have h₁ := (Nat.mul_le_mul_right s b.base).trans hs
  have h₂ := (Nat.mul_le_mul_right (n/J) b.center).trans (Nat.mul_div_le n J)
  rw [mul_assoc,mul_comm (d+1)] at h₁
  omega

theorem BalanceScale.initial_cost (b : BalanceScale d Z J M r δ) (hs : M*s ≤ n) :
    ((s*d:ℕ):ℝ) + ((s*(d+1)^2:ℕ):ℝ) ≤ δ*n := by
  have hh : (M:ℝ)*s ≤ n := by exact_mod_cast hs
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh b.pos.le,
    mul_le_mul_of_nonneg_left b.initial (Nat.cast_nonneg (α:=ℝ) s)]

theorem BalanceScale.center_gain (b : BalanceScale d Z J M r δ) (hn : J ≤ n) :
    5*δ*n < ((n/J:ℕ):ℝ)*quotaBonus d := by
  have hj : 0 < J := by have := b.center;omega
  have hp : 0 < n/J := Nat.div_pos hn hj
  have h : (n:ℝ) ≤ 2*J*((n/J:ℕ):ℝ) := by exact_mod_cast double_div hj hn
  linarith only [mul_le_mul_of_nonneg_left h b.pos.le,
    mul_lt_mul_of_pos_left b.gain (Nat.cast_pos.mpr hp)]

end Papers.Paper01.KimLiu
