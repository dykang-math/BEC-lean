module

public import Papers.Paper01.Parts.Comparison
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

/-- An ordered edge lost from a neighborhood has a missing first or second endpoint. -/
theorem compare_deficits (G : SimpleGraph V) [DecidableRel G.Adj] (z w : V) :
    vertexDeficit G w * width G ≤
      vertexDeficit G z * width G + 2*loss G (G.neighborFinset z) w := by
  let S := G.neighborFinset z
  let W := G.neighborFinset w
  have hc := arcs_loss (width_ge G) S S W W
  rw [arcs_neighborhood,arcs_neighborhood] at hc
  have hm : ((S \ W).card : ℝ) ≤ loss G S w := by
    have ha : ((S \ W).card : ℝ) + into G w S = S.card := sub_neighbor G w S
    rw [loss,le_sub_iff_add_le,ha]
    simpa only [S,G.card_neighborFinset_eq_degree] using (degree_lt_width G z).le
  apply le_of_mul_le_mul_right _ (width_pos G)
  change _ ≤ (vertexDeficit G z * width G + 2*loss G S w)*_
  linarith only [hc,mul_le_mul_of_nonneg_right hm (width_pos G).le,
    vertex_identity G z,vertex_identity G w]

theorem neighbor_deficits (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    ∑ w ∈ G.neighborFinset z, vertexDeficit G w ≤ 3*vertexDeficit G z*width G := by
  have he := Finset.sum_le_sum (s := G.neighborFinset z) fun w _ => compare_deficits G z w
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    G.card_neighborFinset_eq_degree] at he
  have hh := mul_le_mul_of_nonneg_right (degree_lt_width G z).le
    (mul_nonneg (vertexDeficit_mem G z).1.le (width_pos G).le)
  apply le_of_mul_le_mul_right _ (width_pos G)
  linarith only [he,hh,loss_budget G z (Finset.Subset.refl _)]

theorem Scale.sum_bound (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : ∑ v ∈ cluster G ε z, vertexDeficit G v ≤ 4*tolerance G ε z := by
  have hh := sum_loss (U := G.neighborFinset z) (S := cluster G ε z)
    (vertexDeficit G) (fun v _ => (vertexDeficit_mem G v).1.le)
    (fun v _ => (vertexDeficit_mem G v).2)
  linarith only [hh,neighbor_deficits G z,h.tolerance_ge G z,h.added G z]

end Papers.Paper01.Parts
