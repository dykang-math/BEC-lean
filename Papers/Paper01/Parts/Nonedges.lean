module

public import Papers.Paper01.Parts.PartDensity
public import Papers.Shared.GraphTheory.MatchingCover
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

/-- Natural ceiling already truncates a nonpositive surplus to zero. -/
def quota (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :=
  ⌈2*((C.card : ℝ)-width G) + boundary G C / width G⌉₊

theorem nonedges_lower (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    width G * ((C.card : ℝ)-width G) + boundary G C ≤ arcs Gᶜ C C := by
  have he (v) (hv : v ∈ C) :
      (C.card : ℝ)-width G + into G v Cᶜ ≤ into Gᶜ v C := by
    linarith only [width_eq G,into_compl_graph G hv,into_split G v C,
      (Nat.cast_le.mpr (G.degree_le_maxDegree v) : (G.degree v : ℝ) ≤ G.maxDegree)]
  have hu := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hu
  unfold boundary arcs
  linarith only [hu,sq_nonneg ((C.card : ℝ)-width G)]

theorem Scale.missing_degree (h : Scale ε γ) (hz : vertexDeficit G z < γ)
    (hv : v ∈ cluster G ε z) :
    into Gᶜ v (cluster G ε z) ≤ 4*ε*width G := by
  linarith only [into_compl_graph G hv,h.internal hz hv,h.tolerance_le hz,
    (abs_le.mp (h.card_bound G z)).2]

theorem matching_quota {M : Finset (V × V)} (hu : ε ≤ 1/32)
    (hh : Pairs Gᶜ C M) (hc : Covers Gᶜ C M)
    (hd : ∀ v ∈ C, into Gᶜ v C ≤ 4*ε*width G) :
    quota G C ≤ M.card := by
  have hb := width_pos G
  have hm := matching_count hh hc hd
  have hp := mul_le_mul_of_nonneg_right hu (mul_nonneg hb.le (Nat.cast_nonneg M.card))
  have hn := arcs_nonneg G C Cᶜ
  rw [quota,Nat.ceil_le,← le_sub_iff_add_le',div_le_iff₀ hb]
  have hl := nonedges_lower G C
  unfold boundary at hl ⊢
  linarith only [hm,hp,hn,hl]

theorem quota_surplus (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    C.card - D G ≤ quota G C := by
  obtain h|h := le_total C.card (D G)
  · rw [Nat.sub_eq_zero_of_le h]; exact Nat.zero_le _
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sub h]
  apply le_trans _ (Nat.le_ceil (2*((C.card : ℝ)-width G) + boundary G C / width G))
  have hn : 0 ≤ boundary G C / width G := div_nonneg (arcs_nonneg ..) (width_pos G).le
  have he : width G ≤ (C.card : ℝ) := Nat.cast_le.mpr h
  change (C.card : ℝ) - width G ≤ _
  linarith only [hn,he]

theorem Scale.nonedges (h : Scale ε γ) (hz : vertexDeficit G z < γ) :
    ∃ M, Pairs Gᶜ (cluster G ε z) M ∧ (M.card = quota G (cluster G ε z)) ∧
      (cluster G ε z).card - D G ≤ M.card := by
  obtain ⟨N,hN,hc⟩ := maximal_pairs Gᶜ (cluster G ε z)
  have hu := matching_quota h.small hN hc (fun _ hv => h.missing_degree hz hv)
  obtain ⟨M,hm,he⟩ := Finset.exists_subset_card_eq hu
  exact ⟨M,hN.subset hm,he,(quota_surplus G _).trans_eq he.symm⟩

end Papers.Paper01.Parts
