module

public import Papers.Paper01.Rounds.ForecastChange
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
  {A : Type*} {T : Finset A} {a : A → ℝ} {U : A → Finset I}
  {J : I → ℝ} {r : ℕ} {q b : ℝ}

open Shared.FiniteWeights

def projected (T : Finset A) (U : A → Finset I) (a : A → ℝ) (u : I → ℝ) :=
  ∑ j ∈ T, a j * ∑ i ∈ U j, u i

def remaining (T : Finset A) (U : A → Finset I) (a : A → ℝ) (u : I → ℝ) :=
  ∑ j ∈ T, a j * margin (U j) u

/-- The common bounds for line projections and rectangle margins. -/
structure Budget (w : I → ℝ) (T : Finset A) (U : A → Finset I) (a : A → ℝ)
    (q b : ℝ) : Prop where
  nonneg : ∀ j ∈ T, 0 ≤ a j
  mass : ∑ j ∈ T, a j ≤ 100
  localWeight : ∀ j ∈ T, ∑ i ∈ U j, w i ≤ 1
  small : ∀ k, incidence T U a k ≤ q^90/b

variable [Fintype I]

theorem Budget.total (hb : Budget w T U a q b) :
    ∑ i, w i * incidence T U a i ≤ 100 :=
  (incidence_total hb.nonneg hb.localWeight).trans (by rw [one_mul]; exact hb.mass)

theorem Budget.project (hb : Budget w T U a q b) (D : Network I) (p : Bias I) (J : I → ℝ)
    (r : ℕ) :
    Controlled D w p q b (fun x => projected T U a (after D J w p r x)) :=
  controlled_sum (F := fun j x => ∑ i ∈ U j, after D J w p r x i)
    hb.nonneg (fun _ _ _ _ => sum_after_change ..) hb.small hb.total

theorem Budget.remain (hb : Budget w T U a q b) (D : Network I) (p : Bias I) (J : I → ℝ)
    (r : ℕ) :
    Controlled D w p q b (fun x => remaining T U a (after D J w p r x)) :=
  controlled_sum (F := fun j x => margin (U j) (after D J w p r x))
    hb.nonneg (fun _ _ _ _ => margin_change ..) hb.small hb.total

theorem Round.projected_avg (h : Round D w p) (T : Finset A) (U : A → Finset I)
    (a : A → ℝ) (J : I → ℝ) (r : ℕ) :
    p.avg (fun x => projected T U a (after D J w p r x)) =
      projected T U a (forecast J w (r+1)) := by
  unfold projected
  rw [p.avg_sum T (fun j x => a j * ∑ i ∈ U j, after D J w p r x i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [p.avg_mul,p.avg_sum (U j) (fun i x => after D J w p r x i)]
  simp only [h.expected_after]

theorem Round.remaining_avg (h : Round D w p) (ha : ∀ j ∈ T, 0 ≤ a j) (U : A → Finset I)
    (J : I → ℝ) (r : ℕ) :
    remaining T U a (forecast J w (r+1)) ≤
      p.avg (fun x => remaining T U a (after D J w p r x)) := by
  unfold remaining
  rw [p.avg_sum T (fun j x => a j * margin (U j) (after D J w p r x))]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [p.avg_mul]
  exact mul_le_mul_of_nonneg_left (h.expected_margin J r (U j)) (ha j hj)

theorem Round.initial_avg (h : Round D w p) (ha : ∀ j ∈ T, 0 ≤ a j)
    (hq : 0 ≤ q) (g : A → ℝ)
    (hs : ∀ j ∈ T, ∑ i ∈ U j, w i ≤ 1-q)
    (hb : ∀ j ∈ T, interaction D w (U j) (U j) ≤ g j + q) (r : ℕ) :
    (∑ j ∈ T, a j * (θ^2/4 * (1 - g j))) ≤
      p.avg (fun x => remaining T U a (after D 0 w p r x)) := by
  unfold remaining
  rw [p.avg_sum T (fun j x => a j * margin (U j) (after D 0 w p r x))]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [p.avg_mul]
  exact mul_le_mul_of_nonneg_left (h.first_gain hq (hs j hj) (hb j hj) r) (ha j hj)

end Papers.Paper01.Rounds
