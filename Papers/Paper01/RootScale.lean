module

public import Papers.Paper01.FirstFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {s ζ ζ' q B W : ℝ} {d o : ℕ}

/-- One common envelope for the block size, occurrence count and closed degree. -/
def envelope (s : ℝ) (d o : ℕ) := s ^ (d + o + 4)

theorem scale_two (hs : Real.exp 2 ≤ s) : 2 ≤ s := by
  linarith [Real.add_one_le_exp 2]

theorem inverse_bounds (hg : GraphParameters s ζ ζ' q) (hs : Real.exp 2 ≤ s) :
    q⁻¹ ≤ s ∧ (q ^ 200)⁻¹ ≤ s := by
  have hs₁ : 1 ≤ s := by linarith [scale_two hs]
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  obtain ⟨hq,hu,_⟩ := graph_scale hg hs
  have ht : (q ^ 200)⁻¹ ≤ s := by
    apply (inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hs₀ _) 200)
      (pow_le_pow_left₀ (Real.rpow_nonneg hs₀.le _) hg.2.2.2.2.2 200)).trans
    rw [← Real.rpow_mul_natCast hs₀.le, ← Real.rpow_neg hs₀.le]
    exact (Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num : -(-(1:ℝ)/1000 * ↑(200:ℕ)) ≤ 1)
      ).trans_eq (Real.rpow_one _)
  exact ⟨(inv_anti₀ (pow_pos hq 200)
    (pow_le_of_le_one hq.le (by linarith) (by decide : (200:ℕ) ≠ 0))).trans ht,ht⟩

theorem envelope_bounds {N : ℝ} (h : Scale q N) (hg : GraphParameters s ζ ζ' q)
    (hs : Real.exp 2 ≤ s) (hd : B ≤ s ^ d) (o : ℕ) :
    2 ≤ envelope s d o ∧ (blockCap q : ℝ) ≤ envelope s d o ∧
    s ^ o ≤ envelope s d o ∧ linkBound s q B o ≤ envelope s d o := by
  have h₂ := scale_two hs
  have h₁ : 1 ≤ s := by linarith
  have hs₀ := zero_lt_one.trans_le h₁
  obtain ⟨hi,hc⟩ := inverse_bounds hg hs
  let x := s ^ (d + o + 1)
  have hx : s ≤ x := le_self_pow₀ h₁ (by omega)
  have ho : s ^ o ≤ x := pow_le_pow_right₀ h₁ (by omega : o ≤ d + o + 1)
  have hd' : s ^ d * s ≤ x := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ h₁ (by omega : d+1 ≤ d+o+1)
  have he : s ^ o * B ≤ x := by
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ s ^ o)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega : o+d ≤ d+o+1)
  have hr : B / q ≤ x := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul hd hi (inv_nonneg.mpr h.1.le) (by positivity)).trans hd'
  have hf : 8 * x ≤ envelope s d o := by
    unfold x envelope
    rw [show d + o + 4 = 3 + (d + o + 1) by omega, pow_add s 3]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (8:ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h₂ _))
      (by positivity)
  refine ⟨by linarith, by linarith [h.cap], by linarith, ?_⟩
  unfold linkBound
  rw [mul_div_assoc]
  linarith

theorem coeff_estimate (hw : 2 ≤ W) (hm : (blockCap q : ℝ) ≤ W)
    (hs : 0 ≤ s) (ho : s ^ o ≤ W) (hl : linkBound s q B o ≤ W) :
    firstCoeff (blockCap q) s q B o + 1 ≤ W ^ 7 := by
  have hn : 0 ≤ W := by linarith
  have hw₁ : 1 ≤ W := by linarith
  have h₁ : W ≤ W ^ 3 := le_self_pow₀ hw₁ (by decide)
  have h₂ : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hw₁ (by decide)
  have h₃ : 16 ≤ W ^ 4 :=
    (by norm_num : (16:ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hw _)
  have h₄ : 16 * W ^ 3 ≤ W ^ 7 := by
    rw [show (7:ℕ) = 4+3 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  unfold firstCoeff
  calc
    _ ≤ 2 + 2 * W + 2 * W * W + 2 * W * W + W * W * W + 2 * W ^ 2 + 1 := by
      have hl' : 2 * blockCap q * linkBound s q B o ≤ 2 * W * W :=
        (mul_le_mul_of_nonneg_left hl (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by gcongr) hn)
      gcongr
    _ ≤ W ^ 7 := by linarith

/-- The logarithmic decay beats each fixed inverse power uniformly in the graph sizes. -/
theorem rate_power (m : ℕ) (hs : Real.exp (2 * ((m : ℝ) + 1)) ≤ s)
    (hg : GraphParameters s ζ ζ' q) : rate q ≤ (s ^ m)⁻¹ := by
  have hs' : Real.exp 2 ≤ s := (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])).trans hs
  have hs₀ := (Real.exp_pos _).trans_le hs'
  obtain ⟨hq,_,hu⟩ := graph_scale hg hs'
  have hl := (Real.le_log_iff_exp_le hs₀).mpr hs
  have hl₁ : 1 ≤ Real.log s := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hh : (Real.log s) ^ 2 ≤ (q ^ 2)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hl₀.le
      ((le_self_pow₀ hl₁ (by decide : (10:ℕ) ≠ 0)).trans
        ((le_inv_comm₀ (pow_pos hl₀ 10) hq).mpr hu)) _
  have hm : 2 * (m : ℝ) * Real.log s ≤ (Real.log s) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hl₀.le
  calc
    rate q ≤ Real.exp (-((m : ℝ) * Real.log s)) := by
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv, mul_inv]
      linarith
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs₀]

/-- The exponents and the requested power loss are fixed before all instance data. -/
theorem scale_threshold (d o r k : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s →
      Real.exp 2 ≤ s ∧ ∀ ζ ζ' q, GraphParameters s ζ ζ' q →
        envelope s d o ^ r * rate q ≤ (s ^ k)⁻¹ := by
  let m := (d + o + 4) * r + k
  let t := Real.exp (2 * ((m:ℝ) + 1))
  obtain ⟨s₀,h₀⟩ := exists_nat_gt t
  have ht : Real.exp 2 ≤ t := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have ht₀ : 0 < t := Real.exp_pos _
  refine ⟨s₀,Nat.cast_pos.mp (ht₀.trans h₀),?_⟩
  intro s hs
  have he := h₀.le.trans hs
  have hs₀ := ht₀.trans_le he
  refine ⟨ht.trans he,?_⟩
  intro ζ ζ' q hg
  unfold envelope
  rw [← pow_mul]
  apply (mul_le_mul_of_nonneg_left (rate_power m he hg) (by positivity :
    0 ≤ s ^ ((d+o+4)*r))).trans_eq
  unfold m
  rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ hs₀.ne')]

end Papers.Paper01.Blocks
