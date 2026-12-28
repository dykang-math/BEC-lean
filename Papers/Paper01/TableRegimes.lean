module

public import Papers.Paper01.StructuralScales
public import Papers.Paper01.PaletteProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Scales

open scoped Classical
open Parts Coloring Filter Topology

theorem small_log {i : ℕ} (hi : 1 ≤ i) :
    ∀ᶠ k : ℕ in atTop, decay i k ≤ ((Real.log (k:ℝ))^8)⁻¹ := by
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 40).comp tendsto_root
  filter_upwards [eventually_ge_atTop 1,tendsto_root.eventually (eventually_ge_atTop 1),
    hh.eventually_le_const zero_lt_one] with k hk hr ht
  change root k ^ 40 * Real.exp (-(root k)) ≤ 1 at ht
  have hp : (0:ℝ) < root k := zero_lt_one.trans_le hr
  rw [← root_fifth hk,← pow_mul,← one_div,le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg (by simpa using pow_le_pow_right₀ hr hi))

/-- One verification for the palette parameters in both table constructions. -/
theorem palette_regime {i j m : ℕ} {b : ℝ} {β : ℕ → ℝ}
    (hi : 1 ≤ i) (hl : i < 5) (hj : i < j) (hm : 1 ≤ m) (hb : 0 < b)
    (hp : ∀ k, 0 < β k)
    (hu : ∀ᶠ k : ℕ in atTop, β k ≤ 2 * Real.exp (-b*root k^j)) :
    Regime atTop (fun k : ℕ => (k:ℝ)) (fun k => (decay i k)^m / 4) β := by
  refine ⟨tendsto_natCast_atTop_atTop, Eventually.of_forall (fun k =>
    div_pos (pow_pos (decay_pos ..) _) (by norm_num)),Eventually.of_forall hp,?_,?_,?_⟩
  · intro c hc
    filter_upwards [eventually_ge_atTop 1,separate hi hl hc (by norm_num : (0:ℝ) < 1/4) m]
      with k hk he
    rw [Real.rpow_natCast] at he
    rw [nat_rpow hk]
    exact he.trans_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1,small_log hi] with k hk he
    exact (div_le_self (pow_nonneg (decay_pos ..).le _) (by norm_num : (1:ℝ) ≤ 4)).trans
      ((pow_le_of_le_one (decay_pos ..).le (decay_le hk i) (Nat.ne_of_gt hm)).trans he)
  intro c _ a ha
  have h₀ : 0 < a/2/(4:ℝ)^c := by positivity
  filter_upwards [hu,separate hi hj hb h₀ (m*c)] with k hk hh
  apply hk.trans
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [Real.div_rpow (pow_nonneg (decay_pos ..).le _) (by norm_num),
    Real.rpow_natCast_mul (decay_pos ..).le]
  ring

theorem both_regime :
    Regime atTop (fun k : ℕ => (k:ℝ)) (fun k => (structuralEpsilon k)^100 / 4) psi := by
  simp_rw [← decay_one]
  apply palette_regime (j := 2) le_rfl (by decide) (by decide) (by decide) zero_lt_one psi_pos
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [← decay_two hk,neg_one_mul]
  exact le_mul_of_one_le_left (decay_pos 2 k).le (by norm_num)

end Papers.Paper01.Scales
