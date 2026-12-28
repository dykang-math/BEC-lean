module

public import Papers.Paper01.Rounds.RoundScope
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
  {q a : ℝ}

variable [Fintype I]

def selected (D : Network I) (x : I → Bool) := Finset.univ.filter (wins D x)

def countStat (D : Network I) (S : Finset I) (a : ℝ) (x : I → Bool) :=
  a * ∑ i ∈ S, chosen D x i

theorem mem_selected : i ∈ selected D x ↔ wins D x i := by
  simp [selected]

theorem Round.positive (h : Round D w p) (hx : 0 < p.mass x) (hi : i ∈ selected D x) :
    0 < w i := by
  have hn := (mem_selected.mp hi).1
  have hp : p.prob i ≠ 0 := by
    intro hh
    rw [← p.live_eq hx,Bias.live,ite_eq_left hh] at hn
    contradiction
  exact (lt_of_le_of_ne (p.nonneg _) (Ne.symm hp)).trans_le (h.le_weight i)

theorem renew_zero (hi : i ∈ selected D x) (hk : k ∈ D.near i) (w : I → ℝ) (p : Bias I) :
    renew D w p x k = 0 := by
  have hn : ¬ quiet D (D.near k) x := fun h => h i (D.symm hk) (mem_selected.mp hi)
  simp [renew,flag,hn]

theorem countStat_eq (D : Network I) (S : Finset I) (a : ℝ) (x : I → Bool) :
    countStat D S a x = a * ((selected D x ∩ S).card : ℝ) := by
  have he : selected D x ∩ S = S.filter (wins D x) := by
    ext
    simp [selected,and_comm]
  simp [countStat,chosen,flag,he]

omit [Fintype I] in
theorem countStat_scoped (D : Network I) (a : ℝ) (hu : U ⊆ S) :
    Scoped D S (countStat D U a) := by
  intro x y he
  refine congrArg (a * ·) (Finset.sum_congr rfl fun i hi => ?_)
  unfold chosen
  rw [wins_local he (zone_sub D _ (zone_sub D _ (hu hi)))]

theorem Round.countStat_avg (h : Round D w p) (S : Finset I) (a : ℝ) :
    p.avg (countStat D S a) = a * (θ * ∑ i ∈ S, w i) := by
  unfold countStat
  rw [p.avg_mul,p.avg_sum S (fun i x => chosen D x i)]
  simp only [h.expected,← Finset.mul_sum]

theorem countStat_controlled (D : Network I) (p : Bias I) (ha : 0 ≤ a) (hu : a ≤ q^90)
    (hs : a * (∑ i ∈ S, w i) ≤ 100) :
    Controlled D w p q 1 (countStat D S a) := by
  refine ⟨fun i => if i ∈ S then a else 0,?_,?_,?_⟩
  · intro x y _ _
    unfold countStat
    rw [← mul_sub,abs_mul,abs_of_nonneg ha,← Finset.sum_sub_distrib]
    simp only [ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) ha).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) ha
  · intro i
    simp only [div_one]
    split
    · exact ⟨ha,hu⟩
    exact ⟨le_rfl,ha.trans hu⟩
  simp only [mul_ite,mul_zero,Finset.sum_ite_mem,Finset.univ_inter,← Finset.sum_mul]
  rwa [mul_comm]

end Papers.Paper01.Rounds
