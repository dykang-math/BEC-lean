module

public import Papers.Paper01.Parts.UnitDeficit
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε}
  {z x y : V} {u v : f.Node} {i : V × V}

theorem Candidates.neighborhood (h : Candidates f γ a) (s : Scale ε γ) (u : f.Node) :
    (t f.graph u : ℝ) ≤ (1-γ/2)*width G^2 := by
  rcases Frame.cases u with ⟨x,hx,he⟩|⟨z,hz,i,hi,he⟩
  · have ht := mul_le_mul_of_nonneg_right (h.centers.high hx) (sq_nonneg (width G))
    rw [vertex_identity] at ht
    linarith only [ht,h.outside_deficit s he]
  have hh := h.pair_degree s hz hi he
  rw [Frame.closed] at hh
  have hl : (f.graph.degree u : ℝ) ≤ width G / 2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right s.small (width_pos G).le,width_pos G]
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
  have hd : (t f.graph u : ℝ) ≤ (f.graph.degree u : ℝ)^2 := by
    exact_mod_cast t_le_degree_sq f.graph u
  have hg : γ ≤ 1 := by linarith only [s.le,s.small]
  linarith only [hw,hd,mul_le_mul_of_nonneg_right hg (sq_nonneg (width G)),sq_nonneg (width G)]

/-- The degree and ordered neighborhood edge bounds in Lemma 6.3. -/
structure UnitBounds (f : Frame G ε) (γ a : ℝ) : Prop where
  degree : ∀ u, f.closed u ≤ width G
  edges : ∀ u, (t f.graph u : ℝ) ≤ (1-γ/2)*width G^2
  pair : ∀ z, ∀ hz : z ∈ f.Z, ∀ i, ∀ hi : i ∈ f.M z,
    f.closed (f.pair z hz i hi) ≤ 7*ε*width G
  outside : ∀ x, ∀ hx : x ∈ f.free, ∀ z ∈ f.Z,
    f.closed (f.single x hx) ≤ width G - into G x (cluster G ε z) + 5*a*(ε^30)⁻¹*width G
  deficit : ∀ x, ∀ hx : x ∈ f.free,
    (width G^2 - t G x)/2 ≤ width G^2 - t f.graph (f.single x hx)

theorem Candidates.unit_bounds (h : Candidates f γ a) (s : Scale ε γ) : UnitBounds f γ a := by
  refine ⟨h.closed s,h.neighborhood s,fun _ hz _ hi => h.pair_degree s hz hi rfl,?_,
    fun _ _ => h.outside_deficit s rfl⟩
  intro x hx z hz
  rw [← rate_sq]
  exact h.outside_degree s rfl hz

end Papers.Paper01.Parts
