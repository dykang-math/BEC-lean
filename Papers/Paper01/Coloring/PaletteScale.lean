module

public import Papers.Paper01.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical

open Filter

/-- The scale conditions of the palette lemma along any parameter filter.
The underlying variable need not be a natural number. -/
structure Regime {α : Type*} (l : Filter α) (s γ β : α → ℝ) : Prop where
  large : Tendsto s l atTop
  gamma : ∀ᶠ i in l, 0 < γ i
  beta : ∀ᶠ i in l, 0 < β i
  lower : ∀ c : ℝ, 0 < c → ∀ᶠ i in l, (s i)^(-c) ≤ γ i
  upper : ∀ᶠ i in l, γ i ≤ ((Real.log (s i))^8)⁻¹
  little : ∀ c : ℝ, 0 < c → ∀ a : ℝ, 0 < a → ∀ᶠ i in l, β i ≤ a*(γ i)^c

def cutoff (g : ℝ) := (((g/8)^5)^1000)⁻¹

structure SmallScale (s L β : ℝ) : Prop where
  large : 8 ≤ s
  log : 384 ≤ Real.log s
  pos : 0 < L
  slow : 8*L ≤ s
  beta : β ≤ 1/2

theorem cutoff_le {g s c : ℝ} {k : ℕ} (hg : 0 < g) (hs : 1 ≤ s)
    (hc : c*(k:ℝ) = 1/2) (hl : s^(-c) ≤ g)
    (hk : (8:ℝ)^(k+1) ≤ s^((1:ℝ)/2)) : 8*((g/8)^k)⁻¹ ≤ s := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  rw [Real.rpow_neg hp.le] at hl
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (s^c)⁻¹) hl k
  rw [inv_pow,← Real.rpow_mul_natCast hp.le,hc] at h
  rw [div_pow,inv_div,← mul_div_assoc,← pow_succ',div_le_iff₀ (pow_pos hg _)]
  apply hk.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← Real.rpow_add hp]
  norm_num

theorem Regime.small {α : Type*} {l : Filter α} {s γ β : α → ℝ} (h : Regime l s γ β) :
    ∀ᶠ i in l, SmallScale (s i) (cutoff (γ i)) (β i) := by
  have hh : Tendsto (fun x : ℝ => x^((1:ℝ)/2)) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    let b := max 0 a
    have hb : 0 ≤ b := le_max_left _ _
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    have he := Real.rpow_le_rpow (pow_nonneg hb 2) hx (by norm_num : 0 ≤ (1:ℝ)/2)
    rw [← Real.rpow_natCast_mul hb] at he
    norm_num at he
    exact (le_max_right 0 a).trans he
  filter_upwards [h.large.eventually (eventually_ge_atTop 8),
    (Real.tendsto_log_atTop.comp h.large).eventually (eventually_ge_atTop 384),h.gamma,
    h.lower (1/10000) (by norm_num),
    (hh.comp h.large).eventually (eventually_ge_atTop ((8:ℝ)^(5000+1))),
    h.little 1 zero_lt_one (1/2) (by norm_num),h.upper] with i hs ht hg hc hk hb hu
  change 384 ≤ Real.log (s i) at ht
  refine ⟨hs,ht,by unfold cutoff; positivity,?_,?_⟩
  · unfold cutoff
    rw [← pow_mul]
    exact cutoff_le (k := 5000) hg (by linarith) (by norm_num) hc hk
  rw [Real.rpow_one] at hb
  have hm : 1 ≤ Real.log (s i) := by linarith
  have h' := hu.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (n:=8) hm))
  linarith

end Papers.Paper01.Coloring
