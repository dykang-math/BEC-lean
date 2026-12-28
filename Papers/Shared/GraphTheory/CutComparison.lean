module

public import Papers.Shared.GraphTheory.EdgeCounts
public import Papers.Shared.Probability.WeightedPermutation
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U W S T : Finset V} {x y : V} {B : ℝ}

omit [Fintype V] in
theorem sum_loss (f : V → ℝ) (hf : ∀ i ∈ U, 0 ≤ f i) (hw : ∀ i ∈ S \ U, f i ≤ B) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ U, f i + ((S \ U).card : ℝ)*B := by
  have hsub : S ⊆ U ∪ (S \ U) := by
    intro i hi
    by_cases hu : i ∈ U
    · exact Finset.mem_union_left _ hu
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have hd : Disjoint U (S \ U) :=
    Finset.disjoint_left.mpr fun _ hu hs => (Finset.mem_sdiff.mp hs).2 hu
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub ?_).trans
  · rw [Finset.sum_union hd]
    apply add_le_add le_rfl
    exact (Finset.sum_le_sum hw).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  intro i hi hn
  rcases Finset.mem_union.mp hi with hu|hu
  · exact hf i hu
  exact (hn (Finset.mem_sdiff.mp hu).1).elim

theorem into_loss (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S U : Finset V) :
    into G x S ≤ into G x U + (↑(S \ U).card : ℝ) := by
  rw [into_sum,into_sum]
  simpa using sum_loss (S := S) (U := U) (fun i => flag (G.Adj x i))
    (fun _ _ => flag_nonneg _) (fun _ _ => flag_le_one _)

theorem into_overlap (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S U : Finset V) :
    into G x S + into G x U ≤ ((S ∩ U).card : ℝ) + G.degree x := by
  let A := G.neighborFinset x
  have hs : (A ∩ S) ∩ (A ∩ U) ⊆ S ∩ U :=
    Finset.inter_subset_inter Finset.inter_subset_right Finset.inter_subset_right
  have hu : (A ∩ S) ∪ (A ∩ U) ⊆ A := Finset.union_subset
    Finset.inter_subset_left Finset.inter_subset_left
  rw [into,into,← G.card_neighborFinset_eq_degree,← Nat.cast_add,← Nat.cast_add,
    ← Finset.card_inter_add_card_union]
  exact Nat.cast_le.mpr (Nat.add_le_add (Finset.card_le_card hs) (Finset.card_le_card hu))

theorem arcs_loss (hB : (G.maxDegree : ℝ) ≤ B) (U W S T : Finset V) :
    arcs G U W ≤ arcs G S T + (((U \ S).card : ℝ) + (W \ T).card) * B := by
  have he (x : V) (S : Finset V) :=
    (into_le_degree G x S).trans ((Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans hB)
  have hb (U S W : Finset V) :
      arcs G U W ≤ arcs G S W + ((U \ S).card : ℝ)*B :=
    sum_loss _ (fun _ _ => into_nonneg ..) (fun x _ => he x W)
  apply (hb U S W).trans
  rw [arcs_symm G S W,arcs_symm G S T]
  linarith only [hb W T S]

theorem boundary_loss (hB : (G.maxDegree : ℝ) ≤ B) (U W : Finset V) :
    boundary G U ≤ boundary G W + (((U \ W).card : ℝ) + (W \ U).card) * B := by
  have he : Uᶜ \ Wᶜ = W \ U := by ext; simp [and_comm]
  simpa only [boundary,he] using arcs_loss hB U Uᶜ W Wᶜ

theorem sub_neighbor (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    ((S \ G.neighborFinset x).card : ℝ) + into G x S = S.card := by
  rw [into,Finset.inter_comm,← Nat.cast_add,Finset.card_sdiff_add_card_inter]

end Papers.Shared.GraphCounts
