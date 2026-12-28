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

theorem Scale.card_bound (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : |((cluster G ε z).card : ℝ) - width G| ≤ 4*tolerance G ε z := by
  have hn := degree_lt_width G z
  rw [← G.card_neighborFinset_eq_degree] at hn
  have hc (C S : Finset V) : (C.card : ℝ) ≤ ((C \ S).card : ℝ) + S.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := C) (t := S))
  have ha := h.tolerance_ge G z
  have hb := mul_pos (vertexDeficit_mem G z).1 (width_pos G)
  rw [abs_le]
  constructor
  · linarith only [ha,hb,h.lost G z,large_neighborhood G z,hc (G.neighborFinset z) (cluster G ε z)]
  linarith only [ha,hb,h.added G z,hn,hc (cluster G ε z) (G.neighborFinset z)]

theorem Scale.boundary_bound (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : boundary G (cluster G ε z) / width G ≤ 4*tolerance G ε z := by
  have hb := width_pos G
  have hd := boundary_loss (width_ge G) (cluster G ε z) (G.neighborFinset z)
  rw [div_le_iff₀ hb]
  linarith only [hd,sparse_boundary G z,mul_le_mul_of_nonneg_right (h.tolerance_ge G z) hb.le,
    mul_le_mul_of_nonneg_right (h.lost G z) hb.le,mul_le_mul_of_nonneg_right (h.added G z) hb.le,
    mul_pos (vertexDeficit_mem G z).1 (pow_pos hb 2)]

theorem Scale.internal (h : Scale ε γ) (hz : vertexDeficit G z < γ) (hv : v ∈ cluster G ε z) :
    (1-3*ε)*width G ≤ into G v (cluster G ε z) := by
  linarith only [into_loss G v (G.neighborFinset z) (cluster G ε z),mem_cluster.mp hv,
    h.lost G z,h.tolerance_le hz,mul_pos h.pos (width_pos G)]

theorem Scale.external (h : Scale ε γ) (hz : vertexDeficit G z < γ) (hv : v ∉ cluster G ε z) :
    into G v (cluster G ε z) ≤ (1-ε/3)*width G := by
  have he := lt_of_not_ge (mt mem_cluster.mpr hv)
  linarith only [into_loss G v (cluster G ε z) (G.neighborFinset z),he,
    h.added G z,h.tolerance_le hz,mul_pos h.pos (width_pos G)]

end Papers.Paper01.Parts
