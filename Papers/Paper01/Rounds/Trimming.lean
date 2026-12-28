module

public import Papers.Paper01.Rounds.Discard
public import Papers.Shared.Combinatorics.IncidenceSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
  {R : I → Finset I} {q : ℝ}

open Shared.FiniteWeights

/-- R i is the part of the conflict neighborhood still checked at i. -/
structure Trim (D : Network I) (w : I → ℝ) (S : Finset I) (R : I → Finset I)
    (q : ℝ) : Prop where
  sub : ∀ i ∈ S, R i ⊆ D.near i
  cost : ∀ i ∈ S, ∑ k ∈ D.near i \ R i, w k ≤ 1-q
  mixed : ∀ i ∈ S, interaction D w (D.near i \ R i) (R i) ≤ q

variable [Fintype I]

def majorant (D : Network I) (w : I → ℝ) (p : Bias I) (R : I → Finset I)
    (x : I → Bool) (i : I) :=
  w i / stay D p (R i) * flag (quiet D (R i) x)

def proxy (D : Network I) (w : I → ℝ) (p : Bias I) (S : Finset I) (R : I → Finset I)
    (x : I → Bool) :=
  ∑ i ∈ S, majorant D w p R x i

theorem Round.stay_sub_pos (h : Round D w p) (hi : U ⊆ D.near i) :
    0 < stay D p U := lt_of_lt_of_le (by norm_num) (h.stay_sub hi)

theorem Trim.factor (ht : Trim D w S R q) (h : Round D w p) (hq : 0 ≤ q) (hi : i ∈ S) :
    factor D w p i ≤ w i / stay D p (R i) := by
  have he := Finset.sdiff_union_of_subset (ht.sub i hi)
  have hd := h.discard hq he (ht.cost i hi) (ht.mixed i hi)
  rw [Rounds.factor,div_le_div_iff₀ (h.stay_pos i) (h.stay_sub_pos (ht.sub i hi))]
  exact le_trans (le_of_eq (show ρ*w i*stay D p (R i) = w i*(ρ*stay D p (R i)) by ring))
    (mul_le_mul_of_nonneg_left hd (h.nonneg i))

theorem Trim.majorizes (ht : Trim D w S R q) (h : Round D w p) (hq : 0 ≤ q) (x : I → Bool) :
    ∑ i ∈ S, renew D w p x i ≤ proxy D w p S R x := by
  refine Finset.sum_le_sum fun i hi => ?_
  apply mul_le_mul (ht.factor h hq hi) _ (flag_nonneg _)
    (div_nonneg (h.nonneg i) (h.stay_sub_pos (ht.sub i hi)).le)
  by_cases hn : quiet D (D.near i) x
  · have hh : quiet D (R i) x := fun k hk => hn k (ht.sub i hi hk)
    rw [flag,ite_eq_left hn,flag,ite_eq_left hh]
  rw [flag,ite_eq_right hn]
  exact flag_nonneg _

theorem Trim.expected (ht : Trim D w S R q) (h : Round D w p) :
    p.avg (proxy D w p S R) = ∑ i ∈ S, w i := by
  unfold proxy
  rw [p.avg_sum S (fun i x => majorant D w p R x i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold majorant
  rw [p.avg_mul]
  exact div_mul_cancel₀ _ (h.stay_sub_pos (ht.sub i hi)).ne'

end Papers.Paper01.Rounds
