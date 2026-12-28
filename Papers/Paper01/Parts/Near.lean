module

public import Papers.Shared.GraphTheory.CutComparison
public import Papers.Paper01.BlockPairStatistic
public import Papers.Paper01.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

/-- Size parameter in Section 6, in the field used for the estimates. -/
def width (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := D G

theorem width_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    width G = (G.maxDegree : ℝ) + 1 := by
  simp [width,D]

theorem width_pos (G : SimpleGraph V) [DecidableRel G.Adj] : 0 < width G := by
  rw [width_eq]; positivity

theorem width_ge (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℝ) ≤ width G := by
  rw [width_eq]; exact le_add_of_nonneg_right zero_le_one

theorem degree_lt_width (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.degree x : ℝ) < width G := by
  rw [width_eq]
  exact (Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans_lt (lt_add_one _)

theorem vertex_identity (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    vertexDeficit G z * width G ^ 2 = width G ^ 2 - t G z := by
  have hb := width_pos G
  rw [vertexDeficit,← width_eq,sub_mul,one_mul,div_mul_cancel₀ _ (pow_pos hb _).ne']

theorem arcs_neighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    arcs G (G.neighborFinset z) (G.neighborFinset z) = t G z := by
  rw [← Blocks.neighborhood_pairs,Blocks.edgePairs_sum]
  simp only [arcs,into_sum]

def loss (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : V) :=
  width G - into G w S

theorem loss_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : V) :
    0 ≤ loss G S w :=
  sub_nonneg.mpr ((into_le_degree G w S).trans (degree_lt_width G w).le)

theorem near (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    let S := G.neighborFinset z
    width G * (width G - S.card) + ∑ w ∈ S, loss G S w = vertexDeficit G z * width G ^ 2 := by
  dsimp only
  rw [vertex_identity,← arcs_neighborhood]
  unfold loss arcs
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem loss_budget (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hs : S ⊆ G.neighborFinset z) :
    ∑ w ∈ S, loss G (G.neighborFinset z) w ≤ vertexDeficit G z * width G ^ 2 := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => loss_nonneg _ _ w)).trans
  rw [← near]
  apply le_add_of_nonneg_left
  rw [G.card_neighborFinset_eq_degree]
  exact mul_nonneg (width_pos G).le (sub_nonneg.mpr (degree_lt_width G z).le)

theorem large_neighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    (1 - vertexDeficit G z)*width G ≤ ((G.neighborFinset z).card : ℝ) := by
  have he := near G z
  dsimp only at he
  apply le_of_mul_le_mul_left _ (width_pos G)
  linarith only [he,Finset.sum_nonneg (s := G.neighborFinset z)
    (fun w _ => loss_nonneg G (G.neighborFinset z) w)]

theorem sparse_boundary (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    boundary G (G.neighborFinset z) ≤ vertexDeficit G z * width G ^ 2 := by
  apply le_trans _ (loss_budget G z (Finset.Subset.refl _))
  refine Finset.sum_le_sum fun w _ => ?_
  rw [loss,le_sub_iff_add_le',into_split]
  exact (degree_lt_width G w).le

end Papers.Paper01.Parts
