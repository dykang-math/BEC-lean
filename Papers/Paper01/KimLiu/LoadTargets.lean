module

public import Papers.Paper01.KimLiu.LocalCredits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared


open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

variable {v z : ℝ}

variable [Nonempty I] [DecidableRel H.Adj] {E : Finset V}
  {L : (V → I) → V → Finset I} {key : V → V} {x y z' : V} {e : ℝ}

variable {A : Finset V} {f g : V → I} {n : ℕ}

def drift (k d r : ℕ) := ripple k d ((r+1)*(d+1))

/-- Error budget for using the two finite experiments. -/
structure Allowance (n k d r x p a l : ℕ) (e δ : ℝ) : Prop where
  error : 0 ≤ e
  variance : sampleCost n k d ≤ e^2
  margin : (x:ℝ)*δ + a + l + ((k:ℝ)+2)*e + k*(drift k d r:ℝ) + x*(d/((r:ℝ)+1))
    < p*quotaBonus d

def leftTarget (n : ℕ) (A Y : Finset V) (f g : V → I) (i : I) :=
  (n:ℝ)/Fintype.card I - population A f {i} - population Y g {i}

omit [Fintype V] in
theorem target_total (hn : n = X.card + A.card + Y.card) (f g : V → I) :
    (X.card:ℝ) = ∑ i, leftTarget n A Y f g i := by
  have hk : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold leftTarget
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,population_total,population_total,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_div_cancel₀ _ hk.ne',hn]
  push_cast
  ring

omit [Fintype V] [Nonempty I] in
theorem target_lower (hn : n = X.card + A.card + Y.card)
    (hy : |(population Y g {i}:ℝ) - (Y.card:ℝ)/Fintype.card I| ≤ e)
    (ha : (Fintype.card I:ℝ)*drift (Fintype.card I) d r +
      population A f {i} + e < (X.card:ℝ)/Fintype.card I) :
    (Fintype.card I:ℝ)*drift (Fintype.card I) d r < leftTarget n A Y f g i := by
  unfold leftTarget
  rw [hn,Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [ha,(abs_le.mp hy).2,
    (show 0 ≤ (A.card:ℝ)/Fintype.card I by positivity)]

omit [Fintype V] in
theorem target_upper (hn : n = X.card + A.card + Y.card) (f : V → I)
    (hy : ∀ i, |(population Y g {i}:ℝ) - (Y.card:ℝ)/Fintype.card I| ≤ e)
    (he : 0 ≤ e) (T : Finset I) :
    ∑ i ∈ T, leftTarget n A Y f g i ≤
      X.card*((T.card:ℝ)/Fintype.card I) + A.card + Fintype.card I * e := by
  have hh (i : I) : leftTarget n A Y f g i ≤
      (X.card:ℝ)/Fintype.card I + (A.card:ℝ)/Fintype.card I + e := by
    unfold leftTarget
    rw [hn,Nat.cast_add,Nat.cast_add,add_div,add_div]
    linarith only [(abs_le.mp (hy i)).1,Nat.cast_nonneg (α:=ℝ) (population A f {i})]
  apply (Finset.sum_le_sum (s := T) fun i _ => hh i).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_add,mul_add]
  have ht : (T.card:ℝ) ≤ Fintype.card I := by exact_mod_cast Finset.card_le_univ T
  have hk : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha := mul_le_mul_of_nonneg_right ht (show 0 ≤ (A.card:ℝ)/Fintype.card I by positivity)
  rw [mul_div_cancel₀ _ hk.ne'] at ha
  have hx : (T.card:ℝ)*(X.card/(Fintype.card I:ℝ)) =
      X.card*((T.card:ℝ)/Fintype.card I) := by ring
  rw [hx]
  exact add_le_add (add_le_add le_rfl ha) (mul_le_mul_of_nonneg_right ht he)

omit [Nonempty I] in
theorem Allowance.sample (w : Allowance (Fintype.card V) k d r X.card P.card A.card E.card e δ) :
    (2:ℝ)^k*(X.card*((d:ℝ)+1)^2) ≤ e^2 := by
  apply le_trans _ w.variance
  unfold sampleCost
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ _))
      (pow_le_pow_right₀ (by simp) (by decide : 2 ≤ 4)) (by positivity) (by positivity))
    (by positivity) (by positivity)

omit [Fintype V] in
theorem Allowance.cut (w : Allowance k (Fintype.card I) d r X.card P.card A.card E.card e δ)
    (hn : n = X.card + A.card + Y.card) (f : V → I)
    (hy : ∀ i, |(population Y g {i}:ℝ) - (Y.card:ℝ)/Fintype.card I| ≤ e)
    (T : Finset I) (hs : X.card*((T.card:ℝ)/Fintype.card I - δ) +
      P.card*quotaBonus d - E.card ≤ v + e) :
    (∑ i ∈ T, leftTarget n A Y f g i) +
      Fintype.card I*(drift (Fintype.card I) d r:ℝ) + e + X.card*(d/((r:ℝ)+1)) < v := by
  linarith only [hs,w.margin,target_upper hn f hy w.error T]

end Papers.Paper01.KimLiu
