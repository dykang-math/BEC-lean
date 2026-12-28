module

public import Papers.Paper01.Rounds.ForceWin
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

theorem quiet_union (D : Network I) (S U : Finset I) (x : I → Bool) :
    flag (quiet D U x) ≤ flag (quiet D (S ∪ U) x) +
      ∑ k ∈ S, chosen D x k * flag (quiet D U x) := by
  rw [← Finset.sum_mul]
  by_cases hu : quiet D U x
  · have he : quiet D (S ∪ U) x ↔ quiet D S x := by
      refine ⟨fun h i hi => h i (Finset.mem_union_left _ hi),?_⟩
      intro hs i hi
      exact (Finset.mem_union.mp hi).elim (hs i) (hu i)
    rw [he,flag,ite_eq_left hu,mul_one]
    linarith only [quiet_loss D S x]
  rw [flag,ite_eq_right hu,mul_zero,add_zero]
  exact flag_nonneg _

variable [Fintype I]

theorem Round.stay_union (h : Round D w p) (S U : Finset I) :
    stay D p U ≤ stay D p (S ∪ U) +
      (θ * stay D p U * (∑ k ∈ S, w k) + θ^2 * interaction D w S U) := by
  have hu := p.avg_mono (quiet_union D S U)
  rw [p.avg_add,p.avg_sum S (fun k x => chosen D x k * flag (quiet D U x))] at hu
  apply hu.trans
  apply add_le_add le_rfl
  rw [interaction,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (h.win_quiet k U).trans_eq (by ring)

theorem Round.stay_sub (h : Round D w p) (hU : U ⊆ D.near i) :
    (1:ℝ)/2 ≤ stay D p U := by
  have hc := (Finset.sum_le_sum_of_subset_of_nonneg hU
    (fun k _ _ => h.nonneg k)).trans (h.total i)
  apply le_trans _ (h.stay_lower U)
  unfold θ
  linarith only [hc]

theorem Round.discard (h : Round D w p) {q : ℝ} (hq : 0 ≤ q)
    (he : S ∪ U = D.near i) (hs : ∑ k ∈ S, w k ≤ 1-q)
    (hc : interaction D w S U ≤ q) :
    ρ * stay D p U ≤ stay D p (D.near i) := by
  have hh := h.stay_union S U
  rw [he] at hh
  have hb := h.stay_sub (show U ⊆ D.near i by rw [← he]; exact Finset.subset_union_right)
  have hu : 0 ≤ stay D p U := (by norm_num : (0:ℝ) ≤ 1/2).trans hb
  unfold ρ θ
  unfold θ at hh
  linarith only [hh, hc, hq, mul_le_mul_of_nonneg_left hs hu,
    mul_le_mul_of_nonneg_left hb hq]

end Papers.Paper01.Rounds
