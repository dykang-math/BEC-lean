module

public import Papers.Paper01.Definitions

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

theorem delta_pos {d : ℕ} (hd : 0 < d) : 0 < delta d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _

theorem delta_le_one {d : ℕ} (hd : 1 ≤ d) : delta d ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) (by positivity))

theorem isPackingThreshold_iff_exists (ε : ℝ) :
    IsPackingThreshold ε (d₀ ε) ↔ ∃ k, Good ε k :=
  ⟨fun h => ⟨_, h.1⟩, fun h => ⟨Nat.sInf_mem h, fun _ hk => Nat.sInf_le hk⟩⟩

variable {V : Type*} (G : SimpleGraph V)

theorem t_nonneg (v : V) : 0 ≤ t G v :=
  Nat.zero_le _

theorem t_eq_zero_of_triangleFree (h : G.CliqueFree 3) (v : V) [Fintype V] :
    t G v = 0 :=
  (orderedNeighborhoodEdges_eq_twice G v).symm.trans
    (orderedNeighborhoodEdges_eq_zero_of_triangleFree G h v)

variable [Fintype V]

theorem averageT_nonneg : 0 ≤ averageT G :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem averageT_of_card_zero (h : Fintype.card V = 0) : averageT G = 0 := by
  simp [averageT, h]

variable [DecidableRel G.Adj]

theorem t_le_degree_sq (v : V) : t G v ≤ G.degree v ^ 2 := by
  rw [t, ← orderedNeighborhoodEdges_eq_twice]
  exact orderedNeighborhoodEdges_le_degree_sq G v

theorem t_le_maxDegree_sq (v : V) : t G v ≤ G.maxDegree ^ 2 := by
  rw [t, ← orderedNeighborhoodEdges_eq_twice]
  exact orderedNeighborhoodEdges_le_maxDegree_sq G v

theorem mem_lowVertices (η : ℝ) (v : V) :
    v ∈ lowVertices G η ↔ (t G v : ℝ) ≤ (1 - η) * (G.maxDegree : ℝ) ^ 2 := by
  classical
  simp [lowVertices]

theorem notMem_lowVertices (η : ℝ) (v : V) :
    v ∉ lowVertices G η ↔ (1 - η) * (G.maxDegree : ℝ) ^ 2 < t G v := by
  rw [mem_lowVertices, not_le]

theorem lowVertices_antitone : Antitone (lowVertices G) := by
  intro η θ h v hv
  rw [mem_lowVertices] at hv ⊢
  exact hv.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (sq_nonneg _))

theorem lowVertices_eq_univ_of_triangleFree (h : G.CliqueFree 3)
    {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) : lowVertices G η = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  rw [mem_lowVertices, t_eq_zero_of_triangleFree G h, Nat.cast_zero]
  exact mul_nonneg (sub_nonneg.mpr hη.2) (sq_nonneg _)

theorem averageT_le_maxDegree_sq : averageT G ≤ (G.maxDegree : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · rw [averageT_of_card_zero G h]
    exact sq_nonneg _
  apply (div_le_iff₀ (Nat.cast_pos.mpr h : (0 : ℝ) < Fintype.card V)).mpr
  calc
    _ ≤ ∑ _v : V, (G.maxDegree : ℝ) ^ 2 :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast t_le_maxDegree_sq G v
    _ = _ := by simp [mul_comm]

theorem deficit_mem {a : ℝ} {m : ℕ} (ha : 0 ≤ a) (h : a ≤ (m : ℝ) ^ 2) :
    1 - a / ((m : ℝ) + 1) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have hsq : (m : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 :=
    pow_lt_pow_left₀ (lt_add_one _) (Nat.cast_nonneg _) (by decide)
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (h.trans_lt hsq)),
    sub_le_self _ (div_nonneg ha (sq_nonneg _))⟩

theorem vertexDeficit_mem (v : V) : vertexDeficit G v ∈ Set.Ioc (0 : ℝ) 1 :=
  deficit_mem (Nat.cast_nonneg _) (by exact_mod_cast t_le_maxDegree_sq G v)

theorem averageDeficit_mem : averageDeficit G ∈ Set.Ioc (0 : ℝ) 1 :=
  deficit_mem (averageT_nonneg G) (averageT_le_maxDegree_sq G)

theorem averageDeficit_eq_mean (h : 0 < Fintype.card V) :
    averageDeficit G = (∑ v, vertexDeficit G v) / Fintype.card V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr h).ne'
  simp only [averageDeficit, averageT, vertexDeficit, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hn]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_right_comm]

end Papers.Paper01
