module

public import Papers.Paper01.PairedBlocks
public import Papers.Paper01.Basic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared

variable {P X V J : Type*}

/-- Ordered edges between two sets. Overlap is allowed. -/
def edgePairs (G : SimpleGraph X) (A B : Finset X) :=
  (A ×ˢ B).filter fun z => G.Adj z.1 z.2

theorem mem_edgePairs (G : SimpleGraph X) (A B : Finset X) (z : X × X) :
    z ∈ edgePairs G A B ↔ (z.1 ∈ A ∧ z.2 ∈ B) ∧ G.Adj z.1 z.2 := by
  rw [edgePairs, Finset.mem_filter, Finset.mem_product]

theorem edgePairs_sum (G : SimpleGraph X) (A B : Finset X) :
    ((edgePairs G A B).card : ℝ) = ∑ y ∈ A, ∑ z ∈ B, flag (G.Adj y z) := by
  rw [← Finset.sum_product A B (fun z => flag (G.Adj z.1 z.2))]
  exact (Finset.sum_boole (fun z : X × X => G.Adj z.1 z.2) (A ×ˢ B)).symm

theorem edgePairs_le (G : SimpleGraph X) (A B : Finset X) :
    (edgePairs G A B).card ≤ A.card * B.card := by
  rw [← Finset.card_product]
  exact Finset.card_filter_le _ _

def around (G : SimpleGraph X) (x y z : X) := G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

theorem around_symm (G : SimpleGraph X) (x y z : X) :
    around G x y z → around G x z y :=
  fun h => ⟨h.2.1,h.1,h.2.2.symm⟩

theorem around_irrefl (G : SimpleGraph X) (x y : X) : ¬ around G x y y :=
  fun h => h.2.2.ne rfl

variable [Fintype X] (G : SimpleGraph X)

/-- Ordered triples with a fixed first vertex correspond to darts of the induced graph. -/
def aroundDarts (x : X) : ↥(orderedPairs (around G x)) ≃
    (G.induce (G.neighborSet x)).Dart where
  toFun z :=
    let h := (Finset.mem_filter.mp z.property).2
    ⟨(⟨z.val.1,h.1⟩, ⟨z.val.2,h.2.1⟩), h.2.2⟩
  invFun e := ⟨(e.fst.val,e.snd.val), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, e.fst.property, e.snd.property, e.adj⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem around_card (x : X) : (orderedPairs (around G x)).card = t G x := by
  rw [t, ← orderedNeighborhoodEdges_eq_twice, orderedNeighborhoodEdges,
    Nat.card_eq_fintype_card, ← Fintype.card_congr (aroundDarts G x), Fintype.card_coe]

variable [DecidableRel G.Adj]

theorem around_degree (x y : X) :
    (partners (around G x) y).card ≤ G.maxDegree := by
  apply le_trans _ (G.degree_le_maxDegree y)
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun z hz =>
    (G.mem_neighborFinset y z).mpr (Finset.mem_filter.mp hz).2.2.2

theorem neighborhood_pairs (x : X) :
    (edgePairs G (G.neighborFinset x) (G.neighborFinset x)).card = t G x := by
  rw [← around_card]
  congr 1
  ext z
  rw [mem_edgePairs, orderedPairs, G.mem_neighborFinset,
    G.mem_neighborFinset]
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.1,h.1.2,h.2⟩,
    fun h => let t := (Finset.mem_filter.mp h).2
             ⟨⟨t.1,t.2.1⟩, t.2.2⟩⟩

variable [Fintype P] (L : Layout P X J)

def kernel (x : X) (p r : P) : ℝ :=
  ((edgePairs G (part L (G.neighborFinset x) (L.slot p))
    (part L (G.neighborFinset x) (L.slot r))).card : ℝ) /
    ((size L (L.slot p) : ℝ) * size L (L.slot r))

theorem kernel_nonneg (x : X) (p r : P) : 0 ≤ kernel G L x p r := by
  unfold kernel
  positivity

theorem kernel_le (x : X) (p r : P) :
    kernel G L x p r ≤ weight L (G.neighborFinset x) p * weight L (G.neighborFinset x) r := by
  rw [kernel, weight, weight, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (edgePairs_le _ _ _)

variable [Fintype J]

omit [Fintype X] in
theorem sum_parts_two (U : Finset X) (g : X → X → ℝ) :
    (∑ p, ∑ r, (∑ y ∈ part L U (L.slot p), ∑ z ∈ part L U (L.slot r), g y z) /
      ((size L (L.slot p) : ℝ) * size L (L.slot r))) = ∑ y ∈ U, ∑ z ∈ U, g y z := by
  rw [← sum_parts L U (fun y => ∑ z ∈ U, g y z)]
  apply Finset.sum_congr rfl
  intro p _
  let A := part L U (L.slot p)
  have he (r : P) :
      (∑ y ∈ A, ∑ z ∈ part L U (L.slot r), g y z) /
        ((size L (L.slot p) : ℝ) * size L (L.slot r)) =
      (∑ z ∈ part L U (L.slot r), ∑ y ∈ A, g y z) / (size L (L.slot r) : ℝ) /
        size L (L.slot p) := by rw [Finset.sum_comm, div_div, mul_comm]
  rw [Finset.sum_congr rfl (fun r _ => he r)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hh := sum_parts L U (fun z => ∑ y ∈ A, g y z)
  simp only [div_eq_mul_inv] at hh
  rw [hh, Finset.sum_comm]

theorem weight_degree (x : X) :
    ∑ p, weight L (G.neighborFinset x) p = (G.degree x : ℝ) := by
  rw [sum_weight, G.card_neighborFinset_eq_degree]

theorem kernel_mass (x : X) : mass (kernel G L x) = (t G x : ℝ) := by
  unfold mass kernel
  simp only [edgePairs_sum]
  rw [sum_parts_two L (G.neighborFinset x) (fun y z => flag (G.Adj y z)),
    ← edgePairs_sum, neighborhood_pairs]

end Papers.Paper01.Blocks
