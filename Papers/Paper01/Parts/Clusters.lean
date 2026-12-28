module

public import Papers.Paper01.Parts.Near
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

structure Scale (ε γ : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/32
  gamma : 0 < γ
  tight : γ ≤ ε^3

theorem scale_of_pow (he : 0 < ε) (hu : ε ≤ 1/32) (hg : 0 < γ) (ht : γ ≤ ε^100) :
    Scale ε γ :=
  ⟨he,hu,hg,ht.trans (pow_le_pow_of_le_one he.le (hu.trans (by norm_num)) (by decide))⟩

theorem Scale.ratio (h : Scale ε γ) : 4*γ ≤ ε^2 := by
  linarith only [h.tight,mul_le_mul_of_nonneg_right h.small (sq_nonneg ε),sq_nonneg ε]

theorem Scale.le (h : Scale ε γ) : 4*γ ≤ ε :=
  h.ratio.trans (pow_le_of_le_one h.pos.le (h.small.trans (by norm_num)) (by decide))

def cluster (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (z : V) :=
  Finset.univ.filter fun v => (1-ε)*width G ≤ into G v (G.neighborFinset z)

theorem mem_cluster :
    v ∈ cluster G ε z ↔ (1-ε)*width G ≤ into G v (G.neighborFinset z) := by
  rw [cluster,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem Scale.center (h : Scale ε γ) (hz : vertexDeficit G z < γ) :
    z ∈ cluster G ε z := by
  rw [mem_cluster,into_neighbor,← G.card_neighborFinset_eq_degree]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hz,h.le,h.gamma] :
    1 - ε ≤ 1 - vertexDeficit G z) (width_pos G).le).trans (large_neighborhood G z)

/-- Averaging over the overlap improves a coarse intersection into center membership. -/
theorem Scale.meet (h : Scale ε γ) (hz : vertexDeficit G z < γ)
    (hy : vertexDeficit G y < γ) (hu : u ∈ cluster G ε z) (hv : u ∈ cluster G ε y) :
    y ∈ cluster G ε z := by
  let S := G.neighborFinset z
  let T := G.neighborFinset y
  let I := S ∩ T
  have hb := width_pos G
  have hc : width G/2 < I.card := by
    have hi : into G u S + into G u T ≤ (I.card : ℝ) + G.degree u := into_overlap ..
    rw [mem_cluster] at hu hv
    change _ ≤ into G u S at hu
    change _ ≤ into G u T at hv
    linarith only [hi,hu,hv,degree_lt_width G u,mul_le_mul_of_nonneg_right h.small hb.le,hb]
  have hw : ∃ w ∈ I, loss G S w + loss G T w < 4*γ*width G := by
    by_contra! hn
    have hu := Finset.sum_le_sum hn
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hu
    have h₁ : ∑ w ∈ I, loss G S w ≤ vertexDeficit G z * width G^2 :=
      loss_budget G z Finset.inter_subset_left
    have h₂ : ∑ w ∈ I, loss G T w ≤ vertexDeficit G y * width G^2 :=
      loss_budget G y Finset.inter_subset_right
    have hg := h.gamma
    linarith only [hu,h₁,h₂,mul_lt_mul_of_pos_right hz (pow_pos hb 2),
      mul_lt_mul_of_pos_right hy (pow_pos hb 2),mul_lt_mul_of_pos_right hc
        (show 0 < 4*γ*width G by positivity)]
  obtain ⟨w,_,hw⟩ := hw
  have hi : into G w S + into G w T ≤ (I.card : ℝ) + G.degree w := into_overlap ..
  have he : into G y S = I.card := by rw [into, Finset.inter_comm]
  rw [mem_cluster,show into G y (G.neighborFinset z) = (I.card : ℝ) from he]
  unfold loss at hw
  linarith only [hi,hw,degree_lt_width G w,mul_le_mul_of_nonneg_right h.le hb.le]

end Papers.Paper01.Parts
