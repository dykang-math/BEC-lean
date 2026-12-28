module

public import Papers.Paper01.Obstruction
public import Papers.Paper01.DeficitBounds
public import Papers.Shared.Analysis.ProductBounds

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

variable {V W : Type*} [Fintype V] [Fintype W] {n : ℕ}
  {H : SimpleGraph V} {F : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel F.Adj]
  {v : W}

theorem ObstructionWitness.product_le (w : ObstructionWitness n H F) :
    d H F * b H F ≤ n := by
  obtain ⟨_, hv⟩ := w
  have hp := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).mp hv.2.2
  exact_mod_cast hp

theorem ObstructionWitness.order_pos (w : ObstructionWitness n H F) (hd : 1 ≤ d H F) :
    0 < n :=
  order_pos_of_d_mul_b_le H F hd w.product_le

/-- Cancel n after bounding the squared degree product by n times the degree product. -/
theorem ObstructionWitness.product_lower_sq (w : ObstructionWitness n H F) (hn : 0 < n) :
    (1 - delta (d H F) ^ 2) * n < (d H F : ℝ) * b H F := by
  have hp : (d H F : ℝ) * b H F ≤ n := by exact_mod_cast w.product_le
  obtain ⟨_, hv⟩ := w
  apply (mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
  rw [mul_assoc, ← sq]
  refine (hv.1.trans_le hv.2.1).trans_le ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem ObstructionWitness.product_lower (w : ObstructionWitness n H F) (hd : 1 ≤ d H F) :
    (1 - delta (d H F)) * n < (d H F : ℝ) * b H F :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left (delta_sq_le hd) 1)
    (Nat.cast_nonneg _)).trans_lt (w.product_lower_sq (w.order_pos hd))

/-- Use X = Δ(H)^2 for stability and X = (Δ(H) + 1)^2 under the BEC bound. -/
theorem ObstructionWitness.averageT_lower_of_mul_le (w : ObstructionWitness n H F)
    (hd : 1 ≤ d H F) {X : ℝ} (hX : X * (F.maxDegree : ℝ) ^ 2 ≤ (n : ℝ) ^ 2) :
    (1 - delta (d H F) ^ 2) * X < averageT H := by
  obtain ⟨u, hu⟩ := w
  exact factor_lower_of_product_lt (sub_nonneg.mpr ((delta_sq_le hd).trans (delta_le_one hd)))
    (averageT_nonneg H) (sq_nonneg _) (by exact_mod_cast t_le_maxDegree_sq F u) hX hu.1

theorem ObstructionWitness.averageT_lower (w : ObstructionWitness n H F) (hd : 1 ≤ d H F) :
    (1 - delta (d H F) ^ 2) * (H.maxDegree : ℝ) ^ 2 < averageT H := by
  apply w.averageT_lower_of_mul_le hd
  rw [maxDegree_sq_mul_eq]
  obtain ⟨_, hv⟩ := w
  exact hv.2.2

theorem ObstructionAtVertex.t_lower (hv : ObstructionAtVertex n H F v) (hd : 1 ≤ d H F) :
    (1 - delta (d H F) ^ 2) * (F.maxDegree : ℝ) ^ 2 < t F v := by
  have hm : (F.maxDegree : ℝ) ^ 2 * (H.maxDegree : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_comm, maxDegree_sq_mul_eq]
    exact hv.2.2
  exact factor_lower_of_product_lt (sub_nonneg.mpr ((delta_sq_le hd).trans (delta_le_one hd)))
    (Nat.cast_nonneg _) (sq_nonneg _) (averageT_le_maxDegree_sq H) hm
    (hv.1.trans_eq (mul_comm _ _))

theorem ObstructionWitness.lowVertices_weight_lt (w : ObstructionWitness n H F)
    (hc : Fintype.card V = n) (hd : 1 ≤ d H F) (η : ℝ) :
    η * (lowVertices H η).card < delta (d H F) ^ 2 * n :=
  lowVertices_weight_lt_delta_sq H hc (w.order_pos hd) (maxDegrees_pos H F hd).1
    (w.averageT_lower hd) η

theorem ObstructionWitness.card_lowVertices_lt (w : ObstructionWitness n H F)
    (hc : Fintype.card V = n) (hd : 1 ≤ d H F) :
    ((lowVertices H (delta (d H F))).card : ℝ) < delta (d H F) * n :=
  Papers.Paper01.card_lowVertices_lt H hc (w.order_pos hd) (maxDegrees_pos H F hd).1
    (delta_pos hd) (w.averageT_lower hd)

theorem ObstructionWitness.exists_notMem_left (w : ObstructionWitness n H F)
    (hc : Fintype.card V = n) (hd : 1 ≤ d H F) :
    ∃ x, x ∉ lowVertices H (delta (d H F)) :=
  exists_notMem_lowVertices_of_card_lt H hc (delta_le_one hd) (w.card_lowVertices_lt hc hd)

theorem ObstructionAtVertex.notMem_right (hv : ObstructionAtVertex n H F v)
    (hd : 1 ≤ d H F) : v ∉ lowVertices F (delta (d H F)) := by
  rw [notMem_lowVertices]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (delta_sq_le hd) 1)
    (sq_nonneg _)).trans_lt (hv.t_lower hd)

theorem ObstructionWitness.exists_notMem_both (w : ObstructionWitness n H F)
    (hc : Fintype.card V = n) (hd : 1 ≤ d H F) :
    (∃ x, x ∉ lowVertices H (delta (d H F))) ∧
    (∃ y, y ∉ lowVertices F (delta (d H F))) := by
  refine ⟨w.exists_notMem_left hc hd, ?_⟩
  obtain ⟨u, hu⟩ := w
  exact ⟨u, hu.notMem_right hd⟩

/-- The stronger normalization used in the large-degree case of Theorem 1.1. -/
theorem ObstructionWitness.averageDeficit_lt_of_bec (w : ObstructionWitness n H F)
    (hd : 1 ≤ d H F)
    (hbec : (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1) :
    averageDeficit H < delta (d H F) ^ 2 := by
  have hn : (H.maxDegree + 1) * F.maxDegree ≤ n := by
    rw [Nat.mul_add, Nat.mul_one] at hbec
    omega
  have hn' : ((H.maxDegree : ℝ) + 1) * F.maxDegree ≤ n := by exact_mod_cast hn
  rw [averageDeficit, sub_lt_comm, lt_div_iff₀ (by positivity)]
  apply w.averageT_lower_of_mul_le hd
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hn' 2

end Papers.Paper01
