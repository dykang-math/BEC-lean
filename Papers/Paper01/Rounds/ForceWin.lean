module

public import Papers.Paper01.Rounds.FirstGain
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

/-- This update realizes the conditioning on a successful proposal. -/
def forceWin (D : Network I) (k : I) :=
  fill (insert k (earlier D k)) (fun j => decide (j = k))

theorem forceWin_preserves (hi : i ∉ D.near k) (hx : wins D x i) :
    wins D (forceWin D k x) i := by
  have hi' : i ∉ insert k (earlier D k) := by
    intro h
    rcases Finset.mem_insert.mp h with rfl|hm
    · exact hi (D.self _)
    exact hi (earlier_sub D k hm)
  refine ⟨(fill_out hi' _ _).trans hx.1,?_⟩
  intro j hj
  have hn : j ≠ k := fun e => hi (D.symm (e ▸ earlier_sub D i hj))
  unfold forceWin
  by_cases he : j ∈ insert k (earlier D k)
  · rw [fill_in he]
    simp [hn]
  rw [fill_out he]
  exact hx.2 _ hj

theorem forceWin_cost (D : Network I) (U : Finset I) (k : I) (x : I → Bool) :
    flag (quiet D U (forceWin D k x)) ≤ flag (quiet D U x) +
      ∑ j ∈ U ∩ D.near k, chosen D x j := by
  have hn : 0 ≤ ∑ j ∈ U ∩ D.near k, chosen D x j :=
    Finset.sum_nonneg fun _ _ => flag_nonneg _
  by_cases he : quiet D U (forceWin D k x)
  · apply (flag_le_one _).trans
    by_cases hu : quiet D U x
    · rw [flag,ite_eq_left hu]
      exact le_add_of_nonneg_right hn
    unfold quiet at hu
    push Not at hu
    obtain ⟨i,hi,hx⟩ := hu
    have hk : i ∈ D.near k := by
      by_contra hh
      exact he i hi (forceWin_preserves hh hx)
    apply le_add_of_nonneg_of_le (flag_nonneg _)
    apply le_trans _ (Finset.single_le_sum (f := chosen D x) (fun _ _ => flag_nonneg _)
      (Finset.mem_inter.mpr ⟨hi,hk⟩))
    simp [chosen,flag,hx]
  rw [flag,ite_eq_right he]
  exact add_nonneg (flag_nonneg _) hn

variable [Fintype I]

theorem Round.condition_win (h : Round D w p) (k : I) (Φ : (I → Bool) → ℝ) :
    p.avg (fun x => chosen D x k * Φ x) =
      θ * w k * p.avg (fun x => Φ (forceWin D k x)) := by
  rw [← h.expected k]
  simp only [chosen,wins_restricts]
  exact p.condition _ _ _

theorem Round.win_quiet (h : Round D w p) (k : I) (U : Finset I) :
    p.avg (fun x => chosen D x k * flag (quiet D U x)) ≤
      θ * w k * (stay D p U + θ * ∑ i ∈ U ∩ D.near k, w i) := by
  rw [h.condition_win k (fun x => flag (quiet D U x))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg theta_pos.le (h.nonneg k))
  have hb := p.avg_mono (forceWin_cost D U k)
  rw [p.avg_add,p.avg_sum _ (fun j x => chosen D x j)] at hb
  simp only [h.expected,← Finset.mul_sum] at hb
  exact hb

end Papers.Paper01.Rounds
