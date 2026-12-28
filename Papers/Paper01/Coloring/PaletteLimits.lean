module

public import Papers.Paper01.Coloring.PaletteProblem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Filter

variable {s γ β L K a N : ℝ}

theorem relabel_budget (hs : 8 ≤ s) (hk : 0 < K) (hl : 1 ≤ L) (hp : L^7 ≤ s)
    (hb : 0 ≤ β) (he : β*L^8 ≤ 1/32) (hn : N ≤ 3*L) :
    2*(N*(β*K))+(s^7)⁻¹*K+2*((s^7)⁻¹*K)*(2*s^2) < K/L^7 := by
  have hr : 1 ≤ s := by linarith
  have hx : 0 < s := by linarith
  have hy : 0 < L := by linarith
  have h1 : 2*N*β*L^7 < 1/2 := by
    linarith only [he,mul_le_mul_of_nonneg_right hn (show 0 ≤ β*L^7 by positivity)]
  have hh : 10*s^3 ≤ s^7 := by
    have hg : 10 ≤ s^2 := by nlinarith only [hs]
    apply (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ s^3)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hr (by decide)
  have hh' : (1+4*s^2)*L^7 ≤ (1/2)*s^7 := by
    have ht := pow_le_pow_right₀ hr (by decide : 1 ≤ 3)
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+4*s^2 by positivity),
      ht,hh]
  have h2 : (s^7)⁻¹*((1+4*s^2)*L^7) ≤ 1/2 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_comm (s^7)]
    exact hh'
  rw [lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h1 hk,mul_le_mul_of_nonneg_right h2 hk.le]

theorem small_inverse_pow {k : ℕ} (hk : 0 < k) (hh : 1 ≤ s)
    (hg : 0 < γ) (ha : s^(-(1/(2*(k:ℝ)))) ≤ γ)
    (hb : ((8:ℝ)^(k+1))^2 ≤ s) : (((γ/8)^k)⁻¹) ≤ s := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : (1:ℝ)/(2*k)*k = 1/2 := by field_simp
  have h8 : 0 ≤ (8:ℝ)^(k+1) := by positivity
  have ht := Real.rpow_le_rpow (pow_nonneg h8 2) hb (by norm_num : 0 ≤ (1:ℝ)/2)
  rw [← Real.rpow_natCast_mul h8,show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] at ht
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans
    (cutoff_le hg hh he ha ht)

theorem cutoff_power (γ : ℝ) (k : ℕ) : (cutoff γ)^k = ((γ/8)^(5000*k))⁻¹ := by
  rw [cutoff,inv_pow,← pow_mul,← pow_mul,← Nat.mul_assoc]

variable {α : Type*} {l : Filter α} {f g b : α → ℝ}

theorem Regime.slow (h : Regime l f g b) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in l, (cutoff (g i))^k ≤ f i := by
  let m := 5000*k
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [h.large.eventually (eventually_ge_atTop 1),h.gamma,
    h.lower (1/(2*(m:ℝ))) (by positivity),
    h.large.eventually (eventually_ge_atTop (((8:ℝ)^(m+1))^2))] with i hs hg ha hb
  rw [cutoff_power]
  exact small_inverse_pow hm hs hg ha hb

theorem Regime.tiny (h : Regime l f g b) (k : ℕ) (hk : 0 < k) (ha : 0 < a) :
    ∀ᶠ i in l, b i * (cutoff (g i))^k ≤ a := by
  let m := 5000*k
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [h.gamma,h.little m (by positivity) (a/8^m) (by positivity)] with i hg hb
  rw [Real.rpow_natCast] at hb
  rw [cutoff_power,mul_inv_le_iff₀ (by positivity),div_pow]
  exact hb.trans_eq (by rw [div_mul_eq_mul_div,← mul_div_assoc])

theorem Regime.diverges (h : Regime l f g b) : Tendsto (fun i => cutoff (g i)) l atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  filter_upwards [h.gamma,h.upper,(Real.tendsto_log_atTop.comp h.large).eventually
    (eventually_ge_atTop (max 1 a))] with i hg hu hl
  change max 1 a ≤ Real.log (f i) at hl
  have hh := (le_max_left 1 a).trans hl
  have hq : 1 ≤ (Real.log (f i))^8 := one_le_pow₀ hh
  have hv : g i / 8 ≤ 1 := by linarith [hu.trans (inv_le_one_of_one_le₀ hq)]
  have ht : (g i/8)^5000 ≤ ((Real.log (f i))^8)⁻¹ := by
    apply (pow_le_pow_of_le_one (by positivity) hv (by decide : 1 ≤ 5000)).trans
    rw [pow_one]
    linarith
  change a ≤ cutoff (g i)
  rw [cutoff,← pow_mul]
  apply le_trans ((le_max_right 1 a).trans hl)
  apply le_trans (show Real.log (f i) ≤ (Real.log (f i))^8 by
    simpa only [pow_one] using pow_le_pow_right₀ hh (by decide : 1 ≤ 8))
  exact (le_inv_comm₀ (by linarith) (by positivity)).mpr ht

end Papers.Paper01.Coloring
