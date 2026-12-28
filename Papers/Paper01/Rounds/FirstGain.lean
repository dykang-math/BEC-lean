module

public import Papers.Paper01.Rounds.PairBonus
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

def interaction (D : Network I) (w : I → ℝ) (S U : Finset I) :=
  ∑ i ∈ S, w i * ∑ k ∈ U ∩ D.near i, w k

theorem interaction_flip (D : Network I) (w : I → ℝ) (S U : Finset I) :
    interaction D w S U = interaction D w U S := by
  unfold interaction
  simp only [← Finset.sum_ite_mem,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    if_congr ⟨D.symm,D.symm⟩ (mul_comm _ _) rfl

theorem separated_weight (D : Network I) (w : I → ℝ) (S : Finset I) :
    (∑ e ∈ separated D S, w e.1 * w e.2) + interaction D w S S = (∑ i ∈ S, w i)^2 := by
  rw [separated,Finset.sum_filter,Finset.sum_product,interaction,pow_two,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_ite_mem, Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by by_cases h : k ∈ D.near i <;> simp [h]

theorem gain_arithmetic {a b t g q : ℝ} (ha : a ≤ 1-q) (hq : 0 ≤ q)
    (hs : t+b = a^2) (hb : b ≤ g+q) :
    θ^2/4 * (1-g) ≤ 1-a + θ^2/4*t := by
  unfold θ
  linarith only [ha,hq,hs,hb,sq_nonneg (1-a)]

theorem Round.first_gain [Fintype I] {q g : ℝ} (h : Round D w p) (hq : 0 ≤ q)
    (hs : ∑ j ∈ S, w j ≤ 1-q) (hb : interaction D w S S ≤ g+q) (r : ℕ) :
    θ^2/4 * (1-g) ≤ p.avg (fun x => margin S (after D 0 w p r x)) :=
  (gain_arithmetic hs hq (separated_weight D w S) hb).trans
    (h.first_surplus (hs.trans (sub_le_self _ hq)) r)

end Papers.Paper01.Rounds
