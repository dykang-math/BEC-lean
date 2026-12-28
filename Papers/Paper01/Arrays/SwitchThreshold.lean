module

public import Papers.Paper01.Arrays.SwitchPlacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {s ζ ζ' q c₁ c C B : ℝ}

theorem zeta_bounds (hg : GraphParameters s ζ ζ' q) (hl : 16 ≤ Real.log s) :
    max ζ ζ' ≤ ((Real.log s)^2)⁻¹ ∧ max ζ ζ' ≤ 1 := by
  have h := max_le hg.2.1 hg.2.2.2.1
  rw [Real.rpow_neg (by linarith only [hl] : 0 ≤ Real.log s), Real.rpow_two] at h
  exact ⟨h,h.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hl])))⟩

/-- Convert a bound proportional to the larger sparsity parameter into
a uniform budget after charging all the variables of a hit witness. -/
theorem zeta_budget (hg : GraphParameters s ζ ζ' q)
    (hl : 16 ≤ Real.log s) (hB : 0 < B) (hb : 2*B ≤ Real.log s) :
    (hitLimit s : ℝ) * (B * max ζ ζ') ≤ 1 := by
  have hx : 0 < Real.log s := by linarith
  have hk : (hitLimit s : ℝ) ≤ 2 * Real.log s := by
    unfold hitLimit
    linarith only [hl, Nat.ceil_lt_add_one hx.le]
  have hm : 0 < max ζ ζ' := hg.1.trans_le (le_max_left _ _)
  calc
    _ ≤ 2 * Real.log s * (B * ((Real.log s)^2)⁻¹) :=
      mul_le_mul hk (mul_le_mul_of_nonneg_left (zeta_bounds hg hl).1 hB.le)
        (mul_nonneg hB.le hm.le) (by positivity)
    _ = Real.log s * (2*B) / (Real.log s)^2 := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one (by positivity : 0 < (Real.log s)^2)).mpr
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hb hx.le)

theorem exists_switch_scale (hc₁ : 0 < c₁) (hc : 0 < c) (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ ∃ s₀ : ℕ, 0 < s₀ ∧
      ∀ s : ℝ, s₀ ≤ s → ∀ ζ ζ' q : ℝ, GraphParameters s ζ ζ' q →
        SwitchScale c₁ c C t ζ ζ' := by
  let t := min 1 (min (c/4) (c₁*c/4))
  have ht : 0 < t := by unfold t; positivity
  let B := C / t^2
  have hb : 0 < B := by unfold B; positivity
  let D := Real.exp (max 16 (2*B))
  refine ⟨t,ht,⌈D⌉₊,Nat.ceil_pos.mpr (Real.exp_pos _),?_⟩
  intro s h ζ ζ' q hg
  have hs := (Nat.le_ceil D).trans h
  have hl := max_le_iff.mp ((Real.le_log_iff_exp_le
    ((Real.exp_pos _).trans_le hs)).mpr hs)
  have hu := (zeta_bounds hg hl.1).2
  have ht₁ : t ≤ c/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ c₁*c/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ht,min_le_left _ _,by linarith only [ht₁],by linarith only [ht₂],hc₁,
    hg.1,hg.2.2.1,(le_max_left _ _).trans hu,(le_max_right _ _).trans hu,?_⟩
  have hk : 1 ≤ (hitLimit s : ℝ) :=
    le_trans (show 1 ≤ Real.log s by linarith only [hl.1]) (Nat.le_ceil _)
  have hz : 0 < max ζ ζ' := hg.1.trans_le (le_max_left _ _)
  have hi : B * max ζ ζ' ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg hb.le hz.le) hk).trans (zeta_budget hg hl.1 hb hl.2)
  unfold B at hi
  rw [div_mul_eq_mul_div,div_le_one (by positivity : 0 < t^2)] at hi
  exact (mul_le_mul_of_nonneg_left ((min_le_left ζ ζ').trans (le_max_left _ _)) hC.le).trans hi

end Papers.Paper01.Arrays
