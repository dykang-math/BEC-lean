module

public import Papers.Paper01.Parts.PairDegree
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

theorem Candidates.outside_degree (h : Candidates f γ a) (s : Scale ε γ)
    (he : u.val = {x}) (hz : z ∈ f.Z) :
    f.closed u ≤ width G - into G x (cluster G ε z) + 5*a*rate ε^2*width G := by
  let C := cluster G ε z
  let W := G.neighborFinset x ∩ Cᶜ
  have hs : f.graph.neighborFinset u ⊆ f.image W ∪ f.image C ∪ f.shared u := by
    intro v hv
    rcases (f.graph.mem_neighborFinset ..).mp hv with ⟨_,⟨w,hw,y,hy,ha⟩|hc⟩
    · apply Finset.mem_union_left
      by_cases hc : y ∈ C
      · exact Finset.mem_union_right _ (Frame.mem_image.mpr ⟨y,hy,hc⟩)
      rw [he,Finset.mem_singleton] at hw
      subst w
      exact Finset.mem_union_left _ (Frame.mem_image.mpr ⟨y,hy,Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset ..).mpr ha,Finset.mem_compl.mpr hc⟩⟩)
    exact Finset.mem_union_right _ (Frame.mem_shared.mpr hc)
  have hl := (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right ((Finset.card_union_le ..).trans
      (Nat.add_le_add (h.image_card s _) (h.image_cluster s hz))) _))
  rw [f.graph.card_neighborFinset_eq_degree] at hl
  have ht : (f.graph.degree u : ℝ) ≤ into G x Cᶜ + (f.M z).card + (f.shared u).card := by
    change _ ≤ (W.card : ℝ) + _ + _
    exact_mod_cast hl
  have ha := mul_le_mul_of_nonneg_left (one_le_pow₀ s.rate_ge (n := 2))
    (mul_nonneg h.nonneg (width_pos G).le)
  change f.closed u ≤ width G - into G x C + _
  rw [Frame.closed]
  linarith only [ht,h.shared_bound s u,h.count z hz,ha,into_split G x C,width_eq G,
     (Nat.cast_le.mpr (G.degree_le_maxDegree x) : (G.degree x : ℝ) ≤ G.maxDegree)]

theorem Candidates.light_degree (h : Candidates f γ a) (s : Scale ε γ)
    (he : u.val = {x}) (hl : ∀ z ∈ f.Z, ¬ f.heavy u z) :
    f.closed u ≤ width G := by
  have hs : f.graph.neighborFinset u ⊆ f.image (G.neighborFinset x) := by
    intro v hv
    rcases (f.graph.mem_neighborFinset ..).mp hv with ⟨_,⟨w,hw,y,hy,ha⟩|⟨z,hz,hu,_⟩⟩
    · rw [he,Finset.mem_singleton] at hw
      subst w
      exact Frame.mem_image.mpr ⟨y,hy,(G.mem_neighborFinset ..).mpr ha⟩
    exact (hl z hz hu).elim
  have ht := (Finset.card_le_card hs).trans (h.image_card s _)
  rw [f.graph.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at ht
  rw [Frame.closed,width_eq]
  exact add_le_add (Nat.cast_le.mpr (ht.trans (G.degree_le_maxDegree x))) le_rfl

/-- Charge every possible extra neighbor, even if its edge already existed. -/
def Frame.bad (f : Frame G ε) (u : f.Node) :=
  if u.val.card = 1 then f.shared u else f.graph.neighborFinset u

theorem Candidates.single_slack (h : Candidates f γ a) (s : Scale ε γ) (he : u.val = {x}) :
    f.closed u + 2*(f.bad u).card ≤ width G := by
  rw [Frame.bad,ite_eq_left (by simp [he])]
  by_cases hh : ∃ z ∈ f.Z, f.heavy u z
  · obtain ⟨z,hz,y,hy,hc⟩ := hh
    rw [he,Finset.mem_singleton] at hy
    subst y
    have hb : 13*(a*rate ε^2) ≤ ε^15 := by
      linarith only [h.rate_budget s,s.thirty,pow_pos s.pos 30]
    unfold Heavy at hc
    linarith only [h.outside_degree s he hz,h.shared_bound s u,
      mul_le_mul_of_nonneg_right hb (width_pos G).le,hc]
  push Not at hh
  have hn : f.shared u = ∅ := Finset.eq_empty_of_forall_notMem fun _ hm => by
    obtain ⟨z,hz,hg,_⟩ := Frame.mem_shared.mp hm
    exact hh z hz hg
  simpa [hn] using h.light_degree s he hh

theorem Candidates.slack (h : Candidates f γ a) (s : Scale ε γ) (u : f.Node) :
    f.closed u + 2*(f.bad u).card ≤ width G := by
  rcases Frame.cases u with ⟨x,_,he⟩|⟨z,hz,i,hi,he⟩
  · exact h.single_slack s he
  have hn : u.val.card ≠ 1 := by
    rw [he,ends,Finset.card_pair ((h.matching z hz).edge i hi).ne]
    decide
  rw [Frame.bad,ite_eq_right hn,f.graph.card_neighborFinset_eq_degree]
  have hh := h.pair_degree s hz hi he
  unfold Frame.closed at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right s.small (width_pos G).le,width_pos G]

theorem Candidates.closed (h : Candidates f γ a) (s : Scale ε γ) (u : f.Node) :
    f.closed u ≤ width G :=
  (le_add_of_nonneg_right (by positivity)).trans (h.slack s u)

end Papers.Paper01.Parts
