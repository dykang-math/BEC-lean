module

public import Papers.Paper01.Parts.HeavyCounts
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

/-- Real cardinality of the closed neighborhood in the auxiliary graph. -/
def Frame.closed (f : Frame G ε) (u : f.Node) : ℝ := (f.graph.degree u : ℝ) + 1

theorem Frame.closed_eq (f : Frame G ε) (u : f.Node) :
    f.closed u = ((Shared.closedNeighborhood f.graph u).ncard : ℝ) := by
  rw [Shared.closedNeighborhood,← f.graph.coe_neighborFinset,← Finset.coe_insert,
    Set.ncard_coe_finset,Finset.card_insert_of_notMem (by simp),f.graph.card_neighborFinset_eq_degree,
    Nat.cast_add,Nat.cast_one]
  rfl

theorem Frame.closed_le {S : Finset f.Node} (hu : u ∈ S)
    (hn : ∀ v, f.graph.Adj u v → v ∈ S) : f.closed u ≤ S.card := by
  have hs : insert u (f.graph.neighborFinset u) ⊆ S :=
    Finset.insert_subset hu (fun v hv => hn v ((f.graph.mem_neighborFinset ..).mp hv))
  have ht := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp),f.graph.card_neighborFinset_eq_degree] at ht
  rw [Frame.closed]
  exact_mod_cast ht

theorem Candidates.leaving (h : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) (hx : x ∈ cluster G ε z) :
    ((G.neighborFinset x ∩ (cluster G ε z)ᶜ).card : ℝ) ≤ 3*ε*width G := by
  change into G x (cluster G ε z)ᶜ ≤ _
  linarith only [degree_lt_width G x,into_split G x (cluster G ε z),
    s.internal (h.centers.low hz) hx]

theorem Candidates.common_self (h : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) (hi : i ∈ f.M z) (he : u.val = ends i) :
    f.heavy u z := by
  have hx : i.1 ∈ u.val := by simp [he,ends]
  exact h.cluster_heavy s hz hx ((h.matching z hz).inside i hi).1

theorem Candidates.pair_degree (h : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) (hi : i ∈ f.M z) (he : u.val = ends i) :
    f.closed u ≤ 7*ε*width G := by
  let W := fun x => G.neighborFinset x ∩ (cluster G ε z)ᶜ
  have hh := h.common_self s hz hi he
  have hb : f.closed u ≤ ((f.shared u ∪ f.image (W i.1 ∪ W i.2)).card : ℝ) := by
    apply Frame.closed_le (Finset.mem_union_left _ (Frame.mem_shared.mpr ⟨z,hz,hh,hh⟩))
    rintro v ⟨_,⟨x,hx,y,hy,ha⟩|hc⟩
    · by_cases hk : y ∈ cluster G ε z
      · exact Finset.mem_union_left _ (Frame.mem_shared.mpr ⟨z,hz,hh,h.cluster_heavy s hz hy hk⟩)
      have hy' : y ∈ W x := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset ..).mpr ha,Finset.mem_compl.mpr hk⟩
      apply Finset.mem_union_right
      refine Frame.mem_image.mpr ⟨y,hy,?_⟩
      rw [he,ends,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Finset.mem_union_left _ hy'
      exact Finset.mem_union_right _ hy'
    exact Finset.mem_union_left _ (Frame.mem_shared.mpr hc)
  have hu := (Finset.card_union_le (f.shared u) (f.image (W i.1 ∪ W i.2))).trans
    (Nat.add_le_add_left ((h.image_card s _).trans (Finset.card_union_le ..)) _)
  apply hb.trans ((Nat.cast_le.mpr hu).trans ?_)
  rw [Nat.cast_add,Nat.cast_add]
  have hi' := (h.matching z hz).inside i hi
  apply add_le_add (h.shared_bound s u) (add_le_add (h.leaving s hz hi'.1)
    (h.leaving s hz hi'.2)) |>.trans
  have hs : 4*(a*rate ε^2) ≤ ε := by
    linarith only [h.rate_budget s,s.thirty,s.fifteen,pow_pos s.pos 30]
  linarith only [mul_le_mul_of_nonneg_right hs (width_pos G).le]

end Papers.Paper01.Parts
