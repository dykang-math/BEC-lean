module

public import Papers.Paper01.GraphLemmaStatements
public import Papers.Paper01.ParameterBounds

@[expose] public section

noncomputable section

namespace Papers.Paper01

open Filter

theorem d_le_s {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    d G G' ≤ s G G' := by
  rw [s_eq_d_add_one]
  exact Nat.le_succ _

/-- Once the scale exceeds the coefficient, one more integer power suffices. -/
theorem absorb_polynomial_factor {σ M a : ℝ} {c : ℕ}
    (hσ : 1 ≤ σ) (hM : M ≤ σ) (hc : a ≤ (c : ℝ)) :
    M * σ ^ a ≤ σ ^ (c + 1) := by
  have h0 : 0 ≤ σ := zero_le_one.trans hσ
  rw [pow_succ, mul_comm M]
  refine (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg h0 a)).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hσ hc).trans_eq (Real.rpow_natCast σ c)) h0

theorem exists_polynomial_exponent (M a : ℝ) :
    ∃ C : ℕ, ∀ᶠ σ : ℝ in atTop, M * σ ^ a ≤ σ ^ C := by
  obtain ⟨c, hc⟩ := exists_nat_gt a
  refine ⟨c + 1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop M] with σ hσ hM
  exact absorb_polynomial_factor hσ hM hc.le

/-- The value of q in the specialization to Lemma 3.1. -/
def obstructionQ (k : ℕ) : ℝ := delta k ^ 10

theorem obstructionQ_eq_min (k : ℕ) :
    obstructionQ k = min (delta k ^ 2) (delta k ^ 2) ^ 5 := by
  rw [min_self, ← pow_mul]
  rfl

theorem obstructionQ_eq_rpow (k : ℕ) :
    obstructionQ k = (k : ℝ) ^ (-(1 : ℝ) / 10000) := by
  rw [obstructionQ, delta, ← Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show -(1 : ℝ) / 100000 * ↑(10 : ℕ) = -1 / 10000 by norm_num]

theorem obstructionQ_pos {k : ℕ} (hk : 1 ≤ k) : 0 < obstructionQ k :=
  pow_pos (delta_pos hk) 10

theorem obstructionQ_lower {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 1000) ≤ obstructionQ k := by
  rw [obstructionQ_eq_rpow]
  calc
    _ ≤ (k : ℝ) ^ (-(1 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk)
        (Nat.cast_le.mpr (Nat.le_succ k)) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) (by norm_num)

theorem obstructionQ_neg_pow (k : ℕ) :
    obstructionQ k ^ (-(1000 : ℝ)) = (k : ℝ) ^ ((1 : ℝ) / 10) := by
  rw [obstructionQ_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg k),
    show -(1 : ℝ) / 10000 * -1000 = 1 / 10 by norm_num]

theorem obstructionQ_neg_pow_le {k : ℕ} (hk : 1 ≤ k) :
    obstructionQ k ^ (-(1000 : ℝ)) ≤ (k : ℝ) := by
  rw [obstructionQ_neg_pow]
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk)
    (by norm_num : (1 : ℝ) / 10 ≤ 1)).trans_eq (Real.rpow_one _)

/-- Compare L with the eighth power of exp(L^(2/5)) before taking inverses. -/
theorem psi_pow_le_inv_log {m : ℕ} (hL : 1 ≤ Real.log (m : ℝ)) :
    psi m ^ 8 ≤ (Real.log (m : ℝ))⁻¹ := by
  let L := Real.log (m : ℝ)
  have h0 : 0 < L := zero_lt_one.trans_le hL
  let u := L ^ ((2 : ℝ) / 5)
  have hu : 0 ≤ u := Real.rpow_nonneg h0.le _
  have hpow : L ≤ u ^ 8 := by
    unfold u
    rw [← Real.rpow_mul_natCast h0.le]
    exact (Real.rpow_one L).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have he : u ≤ Real.exp u :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  unfold psi
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ h0 (hpow.trans (pow_le_pow_left₀ hu he 8))

theorem delta_sq_le_log_neg_two {k : ℕ} (hk : 1 ≤ k)
    (hL : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ)) (hp : delta k ≤ psi (k + 1) ^ 8) :
    delta k ^ 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
  rw [Real.rpow_neg (zero_le_one.trans hL), Real.rpow_two, ← inv_pow]
  exact pow_le_pow_left₀ (delta_pos hk).le (hp.trans (psi_pow_le_inv_log hL)) 2

theorem eventually_graph_parameters :
    ∀ᶠ k : ℕ in atTop, GraphParameters ((k + 1 : ℕ) : ℝ)
      (delta k ^ 2) (delta k ^ 2) (obstructionQ k) := by
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1),
    eventually_parameter_bounds] with k hk hl hp
  have hL : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    le_trans hl (Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr (Nat.le_succ k)))
  have hz := pow_pos (delta_pos hk) 2
  have hu := delta_sq_le_log_neg_two hk hL hp.2
  exact ⟨hz, hu, hz, hu, obstructionQ_eq_min k, obstructionQ_lower hk⟩

theorem exists_graph_parameter_threshold :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, GraphParameters ((k + 1 : ℕ) : ℝ)
      (delta k ^ 2) (delta k ^ 2) (obstructionQ k) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp eventually_graph_parameters
  exact ⟨max 1 K, Nat.zero_lt_one.trans_le (le_max_left _ _),
    fun k hk => hK k ((le_max_right _ _).trans hk)⟩

end Papers.Paper01
