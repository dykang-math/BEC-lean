module

public import Papers.Shared.GraphTheory.OrientedMatching
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U W S T : Finset V} {x y : V} {B : ℝ}

variable {M : Finset (V × V)}

theorem cover_arcs (h : Pairs G U M) (hc : Covers G U M) :
    arcs G U U ≤ 2 * arcs G (used M) U := by
  have he (x : V) (hx : x ∈ U) :
      into G x U ≤ (if x ∈ used M then into G x U else 0) + into G x (used M) := by
    split
    · exact le_add_of_nonneg_right (into_nonneg ..)
    next hn =>
      rw [zero_add]
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro y hy
      obtain ⟨he,hu⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨he,(hc x hx y hu ((G.mem_neighborFinset ..).mp he)).resolve_left hn⟩
  have ht := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr h.used_sub] at ht
  rw [two_mul,arcs_symm G (used M) U]
  change arcs G U U ≤ arcs G (used M) U + arcs G U (used M) at ht
  rwa [arcs_symm G (used M) U] at ht

theorem matching_count (h : Pairs G U M) (hc : Covers G U M)
    (hd : ∀ x ∈ U, into G x U ≤ B) :
    arcs G U U ≤ 4*B*M.card := by
  apply (cover_arcs h hc).trans
  have hm := Finset.sum_le_sum (s := used M) fun x hx => hd x (h.used_sub hx)
  rw [Finset.sum_const,nsmul_eq_mul,h.used_card,Nat.cast_mul,Nat.cast_ofNat] at hm
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem into_compl_graph (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ U) :
    into G x U + into Gᶜ x U + 1 = (U.card : ℝ) := by
  have he : (G.neighborFinset x ∩ U) ∪ (Gᶜ.neighborFinset x ∩ U) = U.erase x := by
    ext y
    simp only [Finset.mem_union,Finset.mem_inter,SimpleGraph.mem_neighborFinset,
      SimpleGraph.compl_adj,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hv => ⟨hv.1.ne.symm,hv.2⟩)
      (fun hv => ⟨hv.1.1.symm,hv.2⟩),
      fun h => (Classical.em (G.Adj x y)).elim (fun ha => Or.inl ⟨ha,h.2⟩)
        (fun ha => Or.inr ⟨⟨h.1.symm,ha⟩,h.2⟩)⟩
  have hd : Disjoint (G.neighborFinset x ∩ U) (Gᶜ.neighborFinset x ∩ U) := by
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have hh := (Gᶜ.mem_neighborFinset x y).mp (Finset.mem_inter.mp hz).1
    exact ((G.compl_adj x y).mp hh).2 ((G.mem_neighborFinset ..).mp (Finset.mem_inter.mp hy).1)
  rw [into,into,← Nat.cast_add,← Finset.card_union_of_disjoint hd,he]
  exact_mod_cast Finset.card_erase_add_one hx

end Papers.Shared.GraphCounts
