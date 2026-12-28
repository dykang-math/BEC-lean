module

public import Papers.Paper01.Basic

@[expose] public section

namespace Papers.Paper01

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} {α δ η : ℝ}

theorem order_mul_averageT (hc : Fintype.card V = n) (hn : 0 < n) :
    (n : ℝ) * averageT G = ∑ v, (t G v : ℝ) := by
  rw [averageT, hc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

variable [DecidableRel G.Adj]

/-- The unnormalized gap in Section 3 uses the square of the maximum degree. -/
noncomputable def neighborhoodGap (v : V) : ℝ :=
  (G.maxDegree : ℝ) ^ 2 - t G v

theorem neighborhoodGap_nonneg (v : V) : 0 ≤ neighborhoodGap G v := by
  apply sub_nonneg.mpr
  exact_mod_cast t_le_maxDegree_sq G v

theorem le_neighborhoodGap_of_mem {v : V} (hv : v ∈ lowVertices G η) :
    η * (G.maxDegree : ℝ) ^ 2 ≤ neighborhoodGap G v := by
  rw [mem_lowVertices, one_sub_mul] at hv
  exact le_sub_comm.mp hv

theorem lowVertices_le_sum_gap (η : ℝ) :
    η * (lowVertices G η).card * (G.maxDegree : ℝ) ^ 2 ≤ ∑ v, neighborhoodGap G v := by
  have hl := (lowVertices G η).card_nsmul_le_sum (neighborhoodGap G)
    (η * (G.maxDegree : ℝ) ^ 2) (fun _ hv => le_neighborhoodGap_of_mem G hv)
  rw [nsmul_eq_mul, ← mul_assoc, mul_comm _ η] at hl
  exact hl.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _ => neighborhoodGap_nonneg G v))

theorem sum_neighborhoodGap (hc : Fintype.card V = n) :
    ∑ v, neighborhoodGap G v = (n : ℝ) * (G.maxDegree : ℝ) ^ 2 - ∑ v, (t G v : ℝ) := by
  simp only [neighborhoodGap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc]

theorem lowVertices_le_average_gap (hc : Fintype.card V = n) (hn : 0 < n) (η : ℝ) :
    η * (lowVertices G η).card * (G.maxDegree : ℝ) ^ 2 ≤
      n * ((G.maxDegree : ℝ) ^ 2 - averageT G) := by
  rw [mul_sub, order_mul_averageT G hc hn, ← sum_neighborhoodGap G hc]
  exact lowVertices_le_sum_gap G η

/-- No sign assumption on either real parameter is needed for this weighted bound. -/
theorem lowVertices_weight_lt (hc : Fintype.card V = n) (hn : 0 < n)
    (hΔ : 0 < G.maxDegree) (ha : (1 - α) * (G.maxDegree : ℝ) ^ 2 < averageT G) (η : ℝ) :
    η * (lowVertices G η).card < α * n := by
  have hgap : (G.maxDegree : ℝ) ^ 2 - averageT G < α * (G.maxDegree : ℝ) ^ 2 := by
    rw [one_sub_mul] at ha
    exact sub_lt_comm.mp ha
  apply (mul_lt_mul_iff_left₀ (show 0 < (G.maxDegree : ℝ) ^ 2 by positivity)).mp
  refine (lowVertices_le_average_gap G hc hn η).trans_lt ?_
  rw [mul_comm α (n : ℝ), mul_assoc]
  exact mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr hn)

theorem lowVertices_weight_lt_delta_sq (hc : Fintype.card V = n) (hn : 0 < n)
    (hΔ : 0 < G.maxDegree) (ha : (1 - δ ^ 2) * (G.maxDegree : ℝ) ^ 2 < averageT G)
    (η : ℝ) : η * (lowVertices G η).card < δ ^ 2 * n :=
  lowVertices_weight_lt G hc hn hΔ ha η

theorem card_lowVertices_lt (hc : Fintype.card V = n) (hn : 0 < n)
    (hΔ : 0 < G.maxDegree) (hδ : 0 < δ)
    (ha : (1 - δ ^ 2) * (G.maxDegree : ℝ) ^ 2 < averageT G) :
    ((lowVertices G δ).card : ℝ) < δ * n := by
  apply (mul_lt_mul_iff_right₀ hδ).mp
  rw [← mul_assoc, ← sq]
  exact lowVertices_weight_lt_delta_sq G hc hn hΔ ha δ

theorem exists_notMem_lowVertices_of_card_lt (hc : Fintype.card V = n)
    (hδ : δ ≤ 1) (hl : ((lowVertices G δ).card : ℝ) < δ * n) :
    ∃ v, v ∉ lowVertices G δ := by
  have hlt : (lowVertices G δ).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, hc]
    exact Nat.cast_lt.mp (hl.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ))
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨v, hv⟩

theorem exists_notMem_lowVertices_of_averageT (hc : Fintype.card V = n) (hn : 0 < n)
    (hΔ : 0 < G.maxDegree) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (ha : (1 - δ ^ 2) * (G.maxDegree : ℝ) ^ 2 < averageT G) :
    ∃ v, v ∉ lowVertices G δ :=
  exists_notMem_lowVertices_of_card_lt G hc hδ.2 (card_lowVertices_lt G hc hn hΔ hδ.1 ha)

end Papers.Paper01
