module

public import Papers.Paper01.Arrays.ChooseRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds

variable {s ζ ζ' q : ℝ} {n τ : ℕ}

/-- Use the first crossing, including equality. -/
structure Duration (q : ℝ) (τ : ℕ) : Prop where
  pos : 0 < τ
  endBound : ρ^τ ≤ q
  least : ∀ k < τ, q < ρ^k

theorem duration_exists (hq : 0 < q) (hu : q < 1) : ∃ τ, Duration q τ := by
  have he : ∃ k : ℕ, ρ^k ≤ q := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hq (by norm_num [ρ,θ] : ρ < 1)
    exact ⟨k,hk.le⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he,fun k hk => lt_of_not_ge (Nat.find_min he hk)⟩
  apply Nat.pos_of_ne_zero
  intro hz
  have hh := Nat.find_spec he
  rw [hz,pow_zero] at hh
  exact hu.not_ge hh

theorem Duration.lower (h : Duration q τ) : ρ*q < ρ^τ := by
  have hv := h.least (τ-1) (by have := h.pos; omega)
  have he : τ - 1 + 1 = τ := by have := h.pos; omega
  exact (mul_lt_mul_of_pos_left hv rho_pos).trans_eq (by rw [← pow_succ',he])

theorem Duration.factor (h : Duration q τ) (hq : 0 < q) (hn : n ≤ τ) :
    ((ρ^n)^3)⁻¹ ≤ 2*(q^3)⁻¹ := by
  have hb := h.lower.le.trans (pow_le_pow_of_le_one rho_pos.le rho_le_one hn)
  have hh : q^3 / 2 ≤ (ρ^n)^3 := by
    apply le_trans _ (pow_le_pow_left₀ (mul_pos rho_pos hq).le hb 3)
    rw [mul_pow,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [ρ,θ]) (pow_nonneg hq.le _)
  apply (inv_anti₀ (by positivity) hh).trans_eq
  rw [inv_div,div_eq_mul_inv]

theorem Duration.count (h : Duration q τ) (hq : 0 < q) :
    (τ:ℝ) ≤ 100 * Real.log q⁻¹ + 1 := by
  have hn := h.least (τ-1) (by have := h.pos; omega)
  have hl := Real.log_lt_log hq hn
  rw [Real.log_pow,Nat.cast_sub h.pos,Nat.cast_one] at hl
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos rho_pos)
    (sub_nonneg.mpr (show (1:ℝ) ≤ τ by exact_mod_cast h.pos))
  rw [Real.log_inv]
  unfold ρ θ at hb hl
  linarith only [hb,hl]

structure Schedule (s q : ℝ) (τ : ℕ) : Prop extends Duration q τ where
  error : τ*q^2 ≤ q/2
  tests : τ * (hitLimit s : ℝ) ≤ (Real.log s)^2/2

theorem Duration.schedule (h : Duration q τ) (hg : GraphParameters s ζ ζ' q)
    (hs : Real.exp 10 ≤ s) : Schedule s q τ := by
  have h₀ := (Real.exp_pos _).trans_le hs
  have hl := (Real.le_log_iff_exp_le h₀).mpr hs
  have h₁ : 1 ≤ Real.log s := by linarith
  have hl₀ : 0 < Real.log s := zero_lt_one.trans_le h₁
  obtain ⟨hq,_,hu⟩ := graph_scale hg ((Real.exp_le_exp.mpr (by norm_num)).trans hs)
  have hz := Real.log_le_log (Real.rpow_pos_of_pos h₀ _) hg.2.2.2.2.2
  rw [Real.log_rpow h₀] at hz
  have ht := h.count hq
  rw [Real.log_inv] at ht
  have hn : (τ:ℝ) ≤ Real.log s / 5 := by linarith only [hz,ht,hl]
  have hb : Real.log s ≤ q⁻¹ := (le_self_pow₀ h₁ (by decide : (10:ℕ) ≠ 0)).trans
    ((le_inv_comm₀ (pow_pos hl₀ 10) hq).mpr hu)
  refine ⟨h,?_,?_⟩
  · have he : (τ:ℝ) ≤ q⁻¹/2 := by linarith only [hn,hb,hl]
    apply (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq
    field_simp
  have hi : (hitLimit s : ℝ) ≤ 2*Real.log s := by
    unfold hitLimit
    linarith only [Nat.ceil_lt_add_one hl₀.le,hl]
  apply (mul_le_mul hn hi (Nat.cast_nonneg _) (by positivity)).trans
  linarith only [sq_nonneg (Real.log s)]

end Papers.Paper01.Arrays
