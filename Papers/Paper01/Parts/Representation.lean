module

public import Papers.Paper01.Parts.AuxGraph

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε}
  {z x y : V} {u v : f.Node} {i : V × V}

theorem Frame.lift_card (f : Frame G ε) (I : Finset f.Node) :
    (f.lift I).card ≤ 2*I.card := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun u _ => Frame.card_le u)).trans_eq
  simp [Nat.mul_comm]

theorem Frame.lift_inter_card (f : Frame G ε) (S : Finset V) (I : Finset f.Node) :
    (S ∩ f.lift I).card ≤ 2*(f.image S ∩ I).card := by
  apply le_trans _ (f.lift_card (f.image S ∩ I))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hs,hi⟩ := Finset.mem_inter.mp hx
  obtain ⟨u,hu,hx⟩ := Frame.mem_lift.mp hi
  exact Frame.mem_lift.mpr ⟨u,Finset.mem_inter.mpr
    ⟨Frame.mem_image.mpr ⟨x,hx,hs⟩,hu⟩,hx⟩

theorem Candidates.image_card (h : Candidates f γ a) (s : Scale ε γ) (S : Finset V) :
    (f.image S).card ≤ S.card := by
  have hh (u : f.Node) : ∃ x ∈ u.val, u ∈ f.image S → x ∈ S := by
    by_cases hu : u ∈ f.image S
    · obtain ⟨x,hx,hs⟩ := Frame.mem_image.mp hu
      exact ⟨x,hx,fun _ => hs⟩
    rcases Frame.cases u with ⟨x,_,he⟩|⟨_,_,i,_,he⟩
    · exact ⟨x,by simp [he],fun h => (hu h).elim⟩
    exact ⟨i.1,by simp [he,ends],fun h => (hu h).elim⟩
  choose r hr ht using hh
  exact Finset.card_le_card_of_injOn r (fun u hu => ht u hu)
    (fun u _ v _ e => h.unique s (hr u) (e.symm ▸ hr v))

theorem Candidates.image_neighbors (h : Candidates f γ a) (hx : x ∈ u.val) :
    f.image (G.neighborFinset x) ⊆ f.graph.neighborFinset u := by
  intro v hv
  obtain ⟨y,hy,he⟩ := Frame.mem_image.mp hv
  exact (f.graph.mem_neighborFinset ..).mpr (h.edge hx hy ((G.mem_neighborFinset ..).mp he))

theorem Candidates.lift_neighbors (h : Candidates f γ a) (hx : x ∈ u.val)
    (I : Finset f.Node) :
    (G.neighborFinset x ∩ f.lift I).card ≤ 2*(f.graph.neighborFinset u ∩ I).card :=
  (f.lift_inter_card _ I).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card
    (Finset.inter_subset_inter (h.image_neighbors hx) (Finset.Subset.refl _))))

theorem Candidates.image_cluster (h : Candidates f γ a) (s : Scale ε γ) (hz : z ∈ f.Z) :
    (f.image (cluster G ε z)).card ≤ (f.M z).card := by
  have hs : f.image (cluster G ε z) ⊆ (f.M z).attach.image (fun j : ↥(f.M z) => f.pair z hz j.val j.property) := by
    intro u hu
    obtain ⟨x,hx,hc⟩ := Frame.mem_image.mp hu
    obtain ⟨i,hi,he⟩ := h.locate s hz hx hc
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_attach ..,Subtype.ext he.symm⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (Finset.card_attach ..))

end Papers.Paper01.Parts
