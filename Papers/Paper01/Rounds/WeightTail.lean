module

public import Papers.Paper01.Rounds.LocalChange
import Mathlib.Tactic.Linarith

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

variable [Fintype I] {Φ : (I → Bool) → ℝ} {a : ℝ}

/-- A common coefficient budget for all estimators in the round. -/
def Controlled (D : Network I) (w : I → ℝ) (p : Bias I) (q a : ℝ)
    (Φ : (I → Bool) → ℝ) : Prop :=
  ∃ f, Changes D w p Φ f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ q^90/a) ∧
    ∑ i, w i * f i ≤ 100

def deviation (p : Bias I) (q : ℝ) (Φ : (I → Bool) → ℝ) :=
  {x | q^2 < |Φ x - p.avg Φ|}

theorem Controlled.tail (hc : Controlled D w p q a Φ)
    (hr : Round D w p) (hq : 0 < q) (hu : q ≤ tailLimit 100) (ha : 0 < a) :
    p.law.real (deviation p q Φ) ≤ 2 * Real.exp (-a/(2*q)) := by
  obtain ⟨_,hg,hf,hw⟩ := hc
  exact hg.tail hr (by norm_num) hq hu ha hf hw

omit [LinearOrder I] in
theorem outside_deviation (hx : x ∉ deviation p q Φ) :
    p.avg Φ - q^2 ≤ Φ x ∧ Φ x ≤ p.avg Φ + q^2 := by
  have hh := abs_le.mp (not_lt.mp (show ¬ q^2 < |Φ x - p.avg Φ| from hx))
  constructor <;> linarith only [hh.1,hh.2]

theorem Trim.controlled (ht : Trim D w S R q) (h : Round D w p)
    (hs : ∑ i ∈ S, w i ≤ 11)
    (hi : ∀ k, 2 * (∑ i ∈ incident S R k, w i) ≤ q^90) :
    Controlled D w p q 1 (proxy D w p S R) := by
  refine ⟨_,ht.change h,fun k => ⟨?_,?_⟩,?_⟩
  · exact incidence_nonneg _ (fun i _ => mul_nonneg (by norm_num) (h.nonneg i)) _
  · rw [incidence,← Finset.mul_sum,div_one]
    exact hi k
  linarith only [ht.charge h,hs]

theorem Trim.next_weight (ht : Trim D w S R q) (h : Round D w p) (hq : 0 ≤ q)
    (hx : x ∉ deviation p q (proxy D w p S R)) :
    ∑ i ∈ S, renew D w p x i ≤ (∑ i ∈ S, w i) + q^2 := by
  apply (ht.majorizes h hq _).trans
  rw [← ht.expected h]
  exact (outside_deviation hx).2

end Papers.Paper01.Rounds
