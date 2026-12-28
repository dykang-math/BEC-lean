module

public import Papers.Paper01.Parts.Clusters
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

def tolerance (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (z : V) :=
  vertexDeficit G z * width G / ε

theorem Scale.tolerance_le (h : Scale ε γ) (hz : vertexDeficit G z < γ) :
    tolerance G ε z ≤ ε*width G/4 := by
  rw [tolerance,div_le_iff₀ h.pos]
  linarith only [mul_le_mul_of_nonneg_right h.ratio (width_pos G).le,
    mul_lt_mul_of_pos_right hz (width_pos G)]

theorem Scale.tolerance_ge (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : vertexDeficit G z * width G ≤ tolerance G ε z := by
  apply le_div_self (mul_nonneg (vertexDeficit_mem G z).1.le (width_pos G).le)
    h.pos (h.small.trans (by norm_num))

theorem tolerance_of_cost (he : 0 < ε)
    (hc : (U.card : ℝ)*(ε*width G) ≤ vertexDeficit G z * width G ^ 2) :
    (U.card : ℝ) ≤ tolerance G ε z := by
  rw [tolerance, le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ (width_pos G)
  linarith only [hc]

theorem Scale.lost (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    ((G.neighborFinset z \ cluster G ε z).card : ℝ) ≤ tolerance G ε z := by
  refine tolerance_of_cost h.pos (le_trans ?_ (loss_budget G z (Finset.sdiff_subset (t := cluster G ε z))))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  have he := lt_of_not_ge (mt mem_cluster.mpr (Finset.mem_sdiff.mp hv).2)
  unfold loss
  linarith only [he]

theorem Scale.added (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    ((cluster G ε z \ G.neighborFinset z).card : ℝ) ≤ tolerance G ε z := by
  let S := G.neighborFinset z
  have hs : cluster G ε z \ S ⊆ Sᶜ :=
    fun _ hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
  have he := arcs_mono G (Finset.Subset.refl S) hs
  rw [arcs_symm] at he
  refine tolerance_of_cost h.pos (le_trans ?_ (he.trans (sparse_boundary G z)))
  change ((cluster G ε z \ S).card : ℝ)*(ε*width G) ≤ _
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  exact (mul_le_mul_of_nonneg_right (by linarith only [h.small] : ε ≤ 1-ε)
    (width_pos G).le).trans (mem_cluster.mp (Finset.mem_sdiff.mp hv).1)

end Papers.Paper01.Parts
