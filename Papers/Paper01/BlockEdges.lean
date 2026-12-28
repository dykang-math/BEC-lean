module

public import Papers.Paper01.LinkedBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared

variable {P J X V : Type*} [Fintype P] [Fintype X] [Fintype V]
  {q B B' s L : ℝ} {S T A : Finset P} {G H K : SimpleGraph X} {F H' : SimpleGraph V}
  {D : Partition P J q}

def dense (H : SimpleGraph X) (q : ℝ) (U : Finset X) : Prop :=
  ((edgePairs H U U).card : ℝ) > (q ^ 10)⁻¹

def pairFailure (H : SimpleGraph X) (H' : SimpleGraph V) (A : Finset P) (q : ℝ) :
    Set ((P ≃ X) × (P ≃ V)) :=
  {z | dense H q (A.image z.1)} ∪ {z | dense H' q (A.image z.2)}

def j2Failure (D : Partition P J q) (K H : SimpleGraph X) (H' : SimpleGraph V) (j : J) :
    Set ((P ≃ X) × (P ≃ V)) :=
  {z | ∃ k, Linked D K z.1 j k ∧ z ∈ pairFailure H H' (D.cell j ∪ D.cell k) q}

theorem j2_block (D : Partition P J q) (K : SimpleGraph X) (j : J)
    (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (hl : ∀ x, ((close K x).card : ℝ) ≤ L)
    (hg : ∀ x, ((partners H.Adj x).card : ℝ) ≤ 6 * q ^ 999 * Fintype.card P)
    (hf : ∀ v, ((partners H'.Adj v).card : ℝ) ≤ 6 * q ^ 999 * Fintype.card P)
    (σ : P ≃ X) (τ : P ≃ V) (hT : T.card ≤ 3) (hS : S.card ≤ 3) :
    (given (prescription T σ ×ˢ prescription S τ)).real (j2Failure D K H H' j) ≤
      (D.cell j).card * (L * (2 * rate q)) := by
  apply linked_union D K j (mul_nonneg (by norm_num) (rate_nonneg q)) hl
    (fun k => pairFailure H H' (D.cell j ∪ D.cell k) q)
  intro k R ρ hr
  have ha : ((D.cell j ∪ D.cell k).card : ℝ) ≤ 2 * blockCap q := by
    apply (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
    rw [Nat.cast_add, two_mul]
    exact add_le_add (D.bounds j).2 (D.bounds k).2
  have hm := prescription_nonempty R ρ
  have hn := prescription_nonempty S τ
  rw [two_mul]
  exact given_union_two (hm.product hn)
    ((given_product_fst hm hn _).trans_le (edge_tail h hu ha hg ρ
      (hr.trans (room_for_two h.1 h.2.1 hT))))
    ((given_product_snd hm hn _).trans_le (edge_tail h hu ha hf τ
      ((Nat.le_succ _).trans (room_for_one h.1 h.2.1 hS))))

omit [Fintype X] in
theorem induced_le_of_not_dense {U : Finset X} (hu : ¬ dense H q U) :
    (inducedEdges H (U : Set X) : ℝ) ≤ (q ^ 10)⁻¹ := by
  have he := le_of_not_gt hu
  rw [edgePairs_twice, Nat.cast_mul, Nat.cast_ofNat] at he
  linarith [Nat.cast_nonneg (α := ℝ) (inducedEdges H (U : Set X))]

/-- Each neighbor contributes a distinct ordered edge out of the fixed vertex. -/
theorem sparse_neighbors [DecidableRel G.Adj] (hg : G ≤ H) {x : X} {U W : Finset X}
    (hx : x ∈ U) (hw : W ⊆ U) (hu : ¬ dense H q U) :
    ((G.neighborFinset x ∩ W).card : ℝ) ≤ (q ^ 10)⁻¹ := by
  apply le_trans _ (le_of_not_gt hu)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun y => (x,y))
  · intro y hy
    obtain ⟨he,hy'⟩ := Finset.mem_inter.mp hy
    exact (mem_edgePairs H U U _).mpr ⟨⟨hx,hw hy'⟩, hg ((G.mem_neighborFinset x y).mp he)⟩
  · exact fun _ _ _ _ he => congrArg Prod.snd he

variable {σ : P ≃ X} {τ : P ≃ V} {j k : J}

omit [Fintype V] in
theorem not_dense_pair (hj : (σ,τ) ∉ j2Failure D K H H' j) (hl : Linked D K σ j k) :
    ¬ dense H q ((D.cell j).image σ ∪ (D.cell k).image σ) ∧
    ¬ dense H' q ((D.cell j).image τ ∪ (D.cell k).image τ) := by
  rw [← Finset.image_union, ← Finset.image_union]
  exact ⟨fun h => hj ⟨k,hl,Or.inl h⟩, fun h => hj ⟨k,hl,Or.inr h⟩⟩

omit [Fintype V] in
theorem neighbor_light [DecidableRel G.Adj] (hg : G ≤ H) (hk : H ≤ K)
    (hj : (σ,τ) ∉ j2Failure D K H H' j) {x : X} (hx : x ∈ (D.cell j).image σ) :
    Light (D.layout σ) q (G.neighborFinset x) := by
  apply light_of_ceil _ D.lower
  intro i
  change ((G.neighborFinset x ∩ (D.cell i).image σ).card : ℝ) ≤ _
  by_cases hn : (G.neighborFinset x ∩ (D.cell i).image σ).Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_inter.mp hy
    have he := linked_pair D K σ hx hy₂ (hk (hg ((G.mem_neighborFinset _ _).mp hy₁)))
    exact sparse_neighbors hg (Finset.mem_union_left _ hx) Finset.subset_union_right
      (not_dense_pair hj he).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
    positivity

omit [Fintype X] [Fintype V] in
theorem test_light {tests : Finset (GraphTest X V)}
    (hj : ∀ i, (σ,τ) ∉ j3Failure (D.cell i) q tests)
    {t : GraphTest X V} (ht : t ∈ tests) : Light (D.layout σ) q t.1 := by
  apply light_of_ceil _ D.lower
  intro i
  change ((t.1 ∩ (D.cell i).image σ).card : ℝ) ≤ _
  by_cases hn : (t.1 ∩ (D.cell i).image σ).Nonempty
  · exact le_of_not_gt fun h => hj i ⟨t,ht,hn,Or.inl h⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
    positivity

end Papers.Paper01.Blocks
