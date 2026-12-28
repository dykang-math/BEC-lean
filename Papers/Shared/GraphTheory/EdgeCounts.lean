module

public import Papers.Shared.GraphTheory.Neighborhood
public import Papers.Shared.Probability.ConditionalMeans

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U W S T : Finset V} {x y : V} {B : ℝ}

/-- Real counts allow differences of sizes in both directions. -/
def into (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) : ℝ :=
  ((G.neighborFinset x ∩ S).card : ℝ)

def arcs (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :=
  ∑ x ∈ U, into G x W

def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) := arcs G U Uᶜ

theorem into_coe (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    into G x S = (degreeInto G x S : ℝ) := by
  rw [degreeInto,← G.coe_neighborFinset,← Finset.coe_inter,Set.ncard_coe_finset]
  rfl

theorem into_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    0 ≤ into G x S := Nat.cast_nonneg _

theorem into_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    into G x S = ∑ y ∈ S, flag (G.Adj x y) := by
  have he : G.neighborFinset x ∩ S = S.filter (G.Adj x) := by
    ext y
    simp [and_comm]
  rw [into,he]
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : G.Adj x y <;> simp [flag,hy]

theorem into_neighbor (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    into G x (G.neighborFinset x) = G.degree x := by
  rw [into, Finset.inter_self, G.card_neighborFinset_eq_degree]

theorem into_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    into G x S ≤ G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

theorem into_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    into G x S ≤ S.card :=
  Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

theorem into_split (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    into G x S + into G x Sᶜ = G.degree x := by
  have he : G.neighborFinset x ∩ Sᶜ = G.neighborFinset x \ S := by ext; simp
  rw [into,into,he,← Nat.cast_add,Finset.card_inter_add_card_sdiff,
    G.card_neighborFinset_eq_degree]

theorem arcs_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    0 ≤ arcs G U W := Finset.sum_nonneg fun x _ => into_nonneg _ x _

theorem arcs_symm (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    arcs G U W = arcs G W U := by
  simp only [arcs,into_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg flag (propext (G.adj_comm _ _))

theorem arcs_mono (G : SimpleGraph V) [DecidableRel G.Adj] (hu : U ⊆ S) (hw : W ⊆ T) :
    arcs G U W ≤ arcs G S T := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hu
    (fun x _ _ => into_nonneg G x T))
  exact Finset.sum_le_sum fun _ _ => Nat.cast_le.mpr
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) hw))

end Papers.Shared.GraphCounts
