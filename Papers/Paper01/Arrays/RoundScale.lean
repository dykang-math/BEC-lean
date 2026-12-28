module

public import Papers.Paper01.Arrays.EventSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Rounds Shared.Hits

variable {s ζ ζ' q : ℝ} {d o : ℕ}

structure RoundScale (d o : ℕ) (s q : ℝ) : Prop where
  base : 10 ≤ s
  large : Large 11 (d*2+o) (reachPower d o) s
  positive : 0 < q
  limit : q ≤ tailLimit 100
  cheap : s^reachPower d o * (s^reachPower d o * (3 * price q)) ≤ 1/8

theorem RoundScale.half (h : RoundScale d o s q) : q ≤ 1/2 :=
  h.limit.trans ((min_le_left ..).trans (by norm_num))

theorem RoundScale.log_bound (h : RoundScale d o s q) :
    0 < hitLimit s ∧ (hitLimit s : ℝ) ≤ s^reachPower d o := by
  have hs : 1 < s := by linarith only [h.base]
  have hl := Real.log_pos hs
  refine ⟨Nat.ceil_pos.mpr hl,?_⟩
  have ht := Nat.ceil_lt_add_one hl.le
  apply le_trans _ (le_self_pow₀ hs.le (show reachPower d o ≠ 0 by unfold reachPower power; omega))
  unfold hitLimit
  linarith only [ht,Real.log_le_sub_one_of_pos (zero_lt_one.trans hs)]

theorem price_decay (m : ℕ) (hs : Real.exp 2 ≤ s)
    (hl : 4*(m:ℝ) ≤ Real.log s) (hg : GraphParameters s ζ ζ' q) :
    Real.exp (-1/(4*q)) ≤ (s^m)⁻¹ := by
  have hs₀ := (Real.exp_pos _).trans_le hs
  have hl₁ : 1 ≤ Real.log s := by
    linarith only [(Real.le_log_iff_exp_le hs₀).mpr hs]
  have hl₀ := zero_le_one.trans hl₁
  obtain ⟨hq,_,hu⟩ := graph_scale hg hs
  have hv : (Real.log s)^2 ≤ q⁻¹ :=
    (pow_le_pow_right₀ hl₁ (by decide : 2 ≤ 10)).trans
      ((le_inv_comm₀ (pow_pos (zero_lt_one.trans_le hl₁) 10) hq).mpr hu)
  have ht : 4*m*Real.log s ≤ q⁻¹ := (mul_le_mul_of_nonneg_right hl hl₀).trans
    (by rw [← pow_two]; exact hv)
  calc
    _ ≤ Real.exp (-((m:ℝ) * Real.log s)) := by
      rw [Real.exp_le_exp,div_eq_mul_inv,mul_inv]
      linarith only [ht]
    _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hs₀]

theorem price_cheap (k : ℕ) (hs : 48 ≤ s) (he : Real.exp 2 ≤ s)
    (hl : 4*((k+k+1:ℕ):ℝ) ≤ Real.log s) (hg : GraphParameters s ζ ζ' q) :
    s^k * (s^k * (3 * price q)) ≤ 1/8 := by
  have h₀ : 0 < s := by linarith only [hs]
  have hh := price_decay (k+k+1) he hl hg
  unfold price
  calc
    _ ≤ s^k * (s^k * (3 * (2*(s^(k+k+1))⁻¹))) := by gcongr
    _ = 6/s := by rw [pow_succ,pow_add]; field_simp; ring
    _ ≤ 1/8 := by rw [div_le_iff₀ h₀]; linarith only [hs]

theorem round_scale_threshold (d o : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s →
      ∀ ζ ζ' q, GraphParameters s ζ ζ' q → RoundScale d o s q := by
  let k := reachPower d o
  let t := max (max 2 (tailLimit 100)⁻¹)
    (max (4*((k+k+1:ℕ):ℝ)) (Real.exp (((k+(d*2+o)+1:ℕ):ℝ)+1)*11))
  obtain ⟨N,hN⟩ := exists_nat_gt (max 48 (Real.exp t))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  refine ⟨N,Nat.cast_pos.mp ((Real.exp_pos _).trans h₂),?_⟩
  intro s hs ζ ζ' q hg
  have hb := h₁.le.trans hs
  have h₀ := (Real.exp_pos _).trans_le (h₂.le.trans hs)
  have ht := (Real.le_log_iff_exp_le h₀).mpr (h₂.le.trans hs)
  obtain ⟨⟨hl,hc⟩,⟨hm,hh⟩⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp ht
  have he := (Real.le_log_iff_exp_le h₀).mp hl
  obtain ⟨hq,_,hu⟩ := graph_scale hg he
  refine ⟨by linarith,⟨by linarith,hh⟩,hq,hu.trans ?_,price_cheap k hb he hm hg⟩
  have hlog : 1 ≤ Real.log s := by linarith
  exact (inv_le_comm₀ (pow_pos (zero_lt_one.trans_le hlog) 10)
    (tailLimit_pos (by norm_num))).mpr (hc.trans (le_self_pow₀ hlog (by decide)))

end Papers.Paper01.Arrays
