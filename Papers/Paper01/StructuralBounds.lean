module

public import Papers.Paper01.ParameterBounds
public import Papers.Paper01.ObstructionBounds
public import Papers.Paper01.LargeDegreeBEC
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.Paper01

variable {V W : Type*} [Fintype V] [Fintype W] {n : ℕ}

section

variable (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj]

theorem order_lower_iff_bec :
    D H * A F - 1 ≤ n ↔ D H * A F ≤ n + 1 :=
  Nat.sub_le_iff_le_add

theorem d_mul_b_le_of_bec (h : D H * A F ≤ n + 1) : d H F * b H F ≤ n := by
  change (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 at h
  rw [bec_product_eq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
  omega

theorem d_mul_b_le_D_mul_A : d H F * b H F ≤ D H * A F := by
  rw [d_mul_b]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

theorem D_mul_pred_A_le_of_bec (h : D H * A F ≤ n + 1) : D H * (A F - 1) ≤ n := by
  change (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 at h
  rw [Nat.mul_add, Nat.mul_one] at h
  simp only [A, D, Nat.add_sub_cancel]
  omega

theorem A_mul_pred_D_le_of_bec (h : D H * A F ≤ n + 1) : A F * (D H - 1) ≤ n :=
  D_mul_pred_A_le_of_bec F H ((Nat.mul_comm _ _).trans_le h)

end

theorem one_le_order_factor {δ : ℝ} (h0 : 0 ≤ δ) (hh : δ ≤ 1 / 2) :
    1 ≤ (1 + 2 * δ) * (1 - δ) := by
  nlinarith only [mul_nonneg h0 (show 0 ≤ 1 - 2 * δ by linarith)]

variable {H : SimpleGraph V} {F : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel F.Adj]

/-- Bound the order without dividing by the slack factor. -/
theorem ObstructionWitness.order_lt_of_delta_le_half (w : ObstructionWitness n H F)
    (hd : 1 ≤ d H F) (hh : delta (d H F) ≤ 1 / 2) :
    (n : ℝ) < (1 + 2 * delta (d H F)) * ↑(D H * A F) := by
  have hδ := delta_pos hd
  have hpos : 0 < 1 + 2 * delta (d H F) := by positivity
  calc
    (n : ℝ) ≤ (1 + 2 * delta (d H F)) * (1 - delta (d H F)) * n :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_order_factor hδ.le hh)
    _ = (1 + 2 * delta (d H F)) * ((1 - delta (d H F)) * n) := mul_assoc ..
    _ < (1 + 2 * delta (d H F)) * ((d H F : ℝ) * b H F) :=
      mul_lt_mul_of_pos_left (w.product_lower hd) hpos
    _ ≤ (1 + 2 * delta (d H F)) * ↑(D H * A F) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast d_mul_b_le_D_mul_A H F) hpos.le

/-- The average side meets the hypotheses of both structural propositions. -/
theorem ObstructionWitness.structural_deficit_bounds (w : ObstructionWitness n H F)
    (hd : 1 ≤ d H F) (hbec : D H * A F ≤ n + 1)
    (hp : delta (d H F) ≤ psi (d H F + 1) ^ 8) :
    averageDeficit H ≤ delta (d H F) ∧ averageDeficit H < 3 * psi (s H F) ^ 8 := by
  have h := w.averageDeficit_lt_of_bec hd hbec
  rw [s_eq_d_add_one]
  exact ⟨h.le.trans (delta_sq_le hd), h.trans (delta_sq_lt_three_psi_pow hd hp)⟩

end Papers.Paper01
