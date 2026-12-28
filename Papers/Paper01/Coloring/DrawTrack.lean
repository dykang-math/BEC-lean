module

public import Papers.Shared.Probability.FairStep
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Draws

variable {R Q e u w : ℝ} {m j k h : ℕ}

/-- The integer cap k covers every closed neighborhood. The total tolerance
e also pays for rounding up the number of extra removals at each step. -/
structure Constants (Q e : ℝ) (k : ℕ) : Prop where
  pos : 0 < Q
  error : 0 < e
  small : 64*e ≤ Q
  lo : Q ≤ k
  hi : (k:ℝ) ≤ Q+e

structure Track (e : ℝ) (k j m : ℕ) (u : ℝ) : Prop where
  two : 2 ≤ j
  size : (m:ℝ) = j*u
  upper : u ≤ k
  cost : ((k:ℝ)-u+1)*(j:ℝ)^3 ≤ e

def capSize (R Q : ℝ) := ⌈(1 + 2/(R^6))*Q⌉₊

theorem initial_cost (hR : 16 ≤ R) (hQ : R^10 ≤ Q) {j : ℕ} (hj : (j:ℝ) ≤ R) :
    ((capSize R Q:ℝ)-Q+1)*(j:ℝ)^3 ≤ Q/(64*R) := by
  have hr : 0 < R := by linarith
  have hp : 0 < Q := lt_of_lt_of_le (pow_pos hr _) hQ
  have hc : R^6 ≤ Q := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 6 ≤ 10)).trans hQ
  have hk : (capSize R Q:ℝ) ≤ (1+2/R^6)*Q+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hd : (capSize R Q:ℝ)-Q+1 ≤ 4*Q/R^6 := by
    rw [add_mul,one_mul,div_mul_eq_mul_div] at hk
    have hg : 1 ≤ Q/R^6 := (one_le_div (by positivity)).mpr hc
    rw [mul_div_assoc] at hk ⊢
    linarith
  apply (mul_le_mul hd (pow_le_pow_left₀ (Nat.cast_nonneg j) hj 3)
    (by positivity) (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : (16:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (by norm_num) hR _
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ Q*R^4 by positivity)]

theorem start_track (hR : 16 ≤ R) (hQ : R^10 ≤ Q)
    (hj : 2 ≤ j) (hl : (j:ℝ) ≤ R) (hm : (m:ℝ) = j*Q) :
    Constants Q (Q/(64*R)) (capSize R Q) ∧ Track (Q/(64*R)) (capSize R Q) j m Q := by
  have hr : 0 < R := by linarith
  have hp := lt_of_lt_of_le (pow_pos hr 10) hQ
  have hk : Q ≤ (capSize R Q:ℝ) :=
    le_trans (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity))
      (Nat.le_ceil ((1+2/R^6)*Q))
  have hh := initial_cost hR hQ hl
  have ht : (capSize R Q:ℝ)-Q+1 ≤ Q/(64*R) :=
    le_trans (le_mul_of_one_le_right (by linarith)
      (one_le_pow₀ (n:=3) (by exact_mod_cast (show 1 ≤ j by omega)))) hh
  refine ⟨⟨hp,by positivity,?_,hk,by linarith⟩,hj,hm,hk,hh⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hR hp.le,hp]

theorem Track.gap (ht : Track e k j m u) : (k:ℝ)-u+1 ≤ e := by
  have hu := ht.upper
  have hj : 1 ≤ j := le_trans (by decide) ht.two
  exact le_trans (le_mul_of_one_le_right (by linarith)
    (one_le_pow₀ (n := 3) (by exact_mod_cast hj))) ht.cost

theorem Track.lower (ht : Track e k j m u) (hc : Constants Q e k) :
    0 < u ∧ 64*u ≥ 63*Q := by
  constructor <;> linarith only [ht.gap,hc.small,hc.lo,hc.pos]

end Papers.Paper01.Coloring
