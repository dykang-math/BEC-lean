module

public import Papers.Paper01.EmptyConstraints
public import Papers.Paper01.GraphLemmaParameters
public import Papers.Paper01.Obstruction

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

variable {n s₀ : ℕ}

theorem GraphParameters.q_pos {σ ζ ζ' q : ℝ} (h : GraphParameters σ ζ ζ' q) : 0 < q := by
  obtain ⟨hz, _, hz', _, rfl, _⟩ := h
  exact pow_pos (lt_min hz hz') 5

section

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- The degree product is bounded by n and only the smaller degree needs a polynomial bound. -/
theorem graphZ1_of_degree_order (hord : G.maxDegree ≤ G'.maxDegree)
    (hd : 1 ≤ d G G') (hp : d G G' * b G G' ≤ n) :
    GraphZ1 1 n ((d G G' + 1 : ℕ) : ℝ) (obstructionQ (d G G'))
      G.maxDegree G'.maxDegree G G' := by
  have hlo := obstructionQ_neg_pow_le hd
  refine ⟨le_rfl, le_rfl, hlo.trans (Nat.cast_le.mpr (min_le_left _ _)),
    hlo.trans (Nat.cast_le.mpr (min_le_right _ _)), ?_, ?_⟩
  · rw [pow_one, d, min_eq_left hord]
    exact Nat.cast_le.mpr (Nat.le_succ _)
  · rw [d_mul_b] at hp
    have hq := obstructionQ_pos hd
    have h₁ : (1 : ℝ) ≤ 1 + obstructionQ (d G G') / 4 :=
      le_add_of_nonneg_right (by positivity)
    exact le_trans (by exact_mod_cast hp : (G.maxDegree : ℝ) * G'.maxDegree ≤ n)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁)

/-- Failure of the first bound puts the average on the second side, and conversely. -/
theorem obstruction_of_not_graphZ2 (hp : d G G' * b G G' ≤ n)
    (h : ¬ GraphZ2 n (delta (d G G') ^ 2) (delta (d G G') ^ 2) G G') :
    ObstructionWitness n G G' ∨ ObstructionWitness n G' G := by
  rcases not_and_or.mp h with h₁ | h₂
  · obtain ⟨x, hx⟩ := not_forall.mp h₁
    right
    rw [d_comm G G', b_comm G G'] at hp
    refine ⟨x, obstructionAtVertex_of_lt hp ?_⟩
    rw [delta_d_comm G' G, mul_comm (averageT G')]
    exact lt_of_not_ge hx
  · obtain ⟨v, hv⟩ := not_forall.mp h₂
    left
    refine ⟨v, obstructionAtVertex_of_lt hp ?_⟩
    rw [mul_comm (averageT G)]
    exact lt_of_not_ge hv

end

section

variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Use the full graph lemma with no forbidden assignments, tests or extra edges. -/
theorem GraphPackingAt.packs_of_empty {Cdeg Cocc : ℕ} (h : GraphPackingAt Cdeg Cocc s₀)
    {σ ζ ζ' q B B' : ℝ} (hs : (s₀ : ℝ) ≤ σ) (hpar : GraphParameters σ ζ ζ' q)
    (hn : 0 < n) (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hz1 : GraphZ1 Cdeg n σ q B B' G G') (hz2 : GraphZ2 n ζ ζ' G G') :
    Packs G G' := by
  have hB := (Nat.cast_nonneg G.maxDegree).trans hz1.1
  exact (h σ hs ζ ζ' q hpar n hn V W hV hW G G' (fun _ _ => False) ∅ (.inl (fun _ => ∅))
    B B' (forbiddenBounds_empty n hpar.1.le hpar.2.2.1.le) hz1 hz2
    (graphZ3_empty Cocc ((Nat.cast_nonneg s₀).trans hs) B B')
    (graphZ4_empty_left hpar.q_pos.le hB B')).packs

theorem GraphPackingAt.obstruction_of_degree_order (h : GraphPackingAt 1 0 s₀)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hord : G.maxDegree ≤ G'.maxDegree) (hd : 1 ≤ d G G') (hs : s₀ ≤ d G G' + 1)
    (hpar : GraphParameters ((d G G' + 1 : ℕ) : ℝ)
      (delta (d G G') ^ 2) (delta (d G G') ^ 2) (obstructionQ (d G G')))
    (hp : d G G' * b G G' ≤ n) (hnp : ¬ Packs G G') :
    ObstructionWitness n G G' ∨ ObstructionWitness n G' G := by
  have hn := order_pos_of_d_mul_b_le G G' hd hp
  have hz1 := graphZ1_of_degree_order hord hd hp
  apply obstruction_of_not_graphZ2 hp
  intro hz2
  exact hnp (h.packs_of_empty (Nat.cast_le.mpr hs) hpar hn hV hW hz1 hz2)

end

/-- The common degree threshold works for all orders, including ties of the degrees. -/
theorem obstructionAt_of_graphPackingAt {k₀ : ℕ} (h : GraphPackingAt 1 0 s₀)
    (hk : 0 < k₀) (hpar : ∀ k ≥ k₀, GraphParameters ((k + 1 : ℕ) : ℝ)
      (delta k ^ 2) (delta k ^ 2) (obstructionQ k)) :
    ObstructionAt (max s₀ k₀) := by
  intro n V W _ _ hV hW G G' _ _ hmax hp hnp
  obtain ⟨hs, hk'⟩ := max_le_iff.mp hmax
  have hd : 1 ≤ d G G' := hk.trans_le hk'
  have hs' := hs.trans (d_le_s G G')
  rw [s_eq_d_add_one] at hs'
  have hparam := hpar (d G G') hk'
  rcases le_total G.maxDegree G'.maxDegree with hord | hord
  · exact h.obstruction_of_degree_order hV hW hord hd hs' hparam hp hnp
  · rw [d_comm G G', b_comm G G'] at hp
    rw [d_comm G G'] at hd hs' hparam
    exact (h.obstruction_of_degree_order hW hV hord hd hs' hparam hp
      (not_packs_comm.mp hnp)).symm

theorem lemma31_of_lemma41 (h41 : Lemma41) : Lemma31 := by
  obtain ⟨s₀, hs, h⟩ := h41 1 0
  obtain ⟨k₀, hk, hp⟩ := exists_graph_parameter_threshold
  exact ⟨max s₀ k₀, hs.trans_le (le_max_left _ _), obstructionAt_of_graphPackingAt h hk hp⟩

end Papers.Paper01
