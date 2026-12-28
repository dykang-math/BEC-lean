module

public import Papers.Paper01.Arrays.IndependentChoices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared Shared.Hits Shared.Draws MeasureTheory ProbabilityTheory

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}
  {u v : Switch P X} {D : Menu P X}

variable {U : Finset (P × X)}
variable {F : ↥H → Menu P X}

def switchLog (C t : ℝ) := max 16 (max (2 * (18/t^3)) (2 * (112 * switchCost C t)))

theorem switch_limits (hg : GraphParameters s ζ ζ' q) (ht : 0 < t) (hC : 0 < C)
    (hs : switchLog C t ≤ Real.log s) (hp : 0 < s) :
    2 ≤ hitLimit s ∧ (hitLimit s : ℝ) ≤ s^1 ∧ 18 * max ζ ζ' ≤ t^3 ∧
      (hitLimit s : ℝ) * (2 * (7 * (switchCost C t * max ζ ζ'))) ≤ 1/8 := by
  obtain ⟨hl,hb⟩ := max_le_iff.mp hs
  have hk : 2 ≤ (hitLimit s : ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    linarith only [hl]
  have hu : (hitLimit s : ℝ) ≤ s^1 := by
    rw [pow_one]
    have h₁ : (hitLimit s : ℝ) < Real.log s + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hl])
    linarith only [h₁,Real.log_le_sub_one_of_pos hp]
  have hw := switchCost_pos hC ht
  have hz : 0 < max ζ ζ' := hg.1.trans_le (le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
  refine ⟨by exact_mod_cast hk,hu,?_,?_⟩
  · have h := zeta_budget hg hl (by positivity) h₁
    have hx := (le_mul_of_one_le_left (show 0 ≤ 18/t^3 * max ζ ζ' by positivity)
      (show 1 ≤ (hitLimit s : ℝ) by linarith only [hk])).trans h
    rwa [div_mul_eq_mul_div,div_le_one (by positivity : 0 < t^3)] at hx
  · linarith only [zeta_budget hg hl (by positivity) h₂]

variable [Fintype X] [Fintype J]

/-- Use the same simultaneous realization for binary exclusions and all tests. -/
theorem Batch.place (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hh : Hypotheses A (enlarged A T) d o s ζ ζ' q)
    (ht : 0 < t) (hC : 0 < C) (hs : switchLog C t ≤ Real.log s)
    (hl : Large (switchCost C t) (d * 2 + o) 1 s) : Placement A T s := by
  have hg := hh.parameters
  have hz : 16 ≤ Real.log s := (le_max_left _ _).trans hs
  have hu := (zeta_bounds hg hz).2
  obtain ⟨hk,hk',_,hb⟩ := switch_limits hg ht hC hs (lt_of_lt_of_le (by norm_num) hl.1)
  let add := fun (i : ↥H) u => added i.val u
  let bad := fun (i j : ↥H) => Conflict A i.val j.val
  have hc : ∀ i, ∀ a ∈ options A F i,
      (∑ j, freq (options A F j) (bad i j a)) ≤ 7 * (switchCost C t * max ζ ζ') :=
    fun i a ha => h.conflict_cost hr hg ht hC hu hh.a2 i.val a (Finset.mem_filter.mp ha).2
  have hhits : ∀ U ∈ enlarged A T,
      ∑ i, freq (options A F i) (fun u => (U ∩ add i u).Nonempty) ≤ switchCost C t :=
    fun _ hU => (h.test_cost hr hg ht hC hu hh.a2 hU).trans
      (mul_le_of_le_one_right (switchCost_pos hC ht).le hu)
  obtain ⟨g,hg',hpair,hcount⟩ := hh.a1.choose_options hl (options A F)
    (fun i => (h.stock i).nonempty) (fun i => L.slot i.val.1) add bad
    (fun _ _ _ _ hconf => Conflict.symm hconf) (fun i _ he => (h.built i).written he)
    hk le_rfl hk' hb hc hhits
  have hready : Ready A M g :=
    ⟨h.fills,fun i => (h.built i).choices _ (Finset.mem_filter.mp (hg' i)).1,
      fun i => (Finset.mem_filter.mp (hg' i)).2,hpair⟩
  exact hready.placement hr hz hcount

theorem Retained.place (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (h : Hypotheses A T d o s ζ ζ' q) (sc : SwitchScale c₁ c C t ζ ζ')
    (hC : 0 < C) (hs : switchLog C t ≤ Real.log s)
    (hl : Large (switchCost C t) (d * 2 + (d + o + 2)) 1 s) :
    Placement A T s := by
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hl.1
  have h₂ : Real.exp 2 ≤ s :=
    (Real.le_log_iff_exp_le hp).mp ((show (2:ℝ) ≤ 16 by norm_num).trans
      ((le_max_left _ _).trans hs))
  obtain ⟨H,F,hF⟩ := hr.batch h sc (switch_limits h.parameters sc.pos hC hs hp).2.2.1
  exact hF.place hr (h.enlarge h₂) sc.pos hC hs hl

end Papers.Paper01.Arrays
