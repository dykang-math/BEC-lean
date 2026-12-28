module

public import Papers.Paper01.PartsProof

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ}

/-- Centers and the candidate pairs in each part, before any colors are assigned. -/
structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) where
  Z : Finset V
  M : V → Finset (V × V)

/-- The original part conditions, with no estimates on the auxiliary graph. -/
structure Candidates (f : Frame G ε) (γ a : ℝ) : Prop where
  centers : Centers G ε γ f.Z
  nonneg : 0 ≤ a
  small : a ≤ ε^60
  matching : ∀ z ∈ f.Z, Pairs Gᶜ (cluster G ε z) (f.M z)
  size : ∀ z ∈ f.Z, |((cluster G ε z).card : ℝ) - width G| ≤ a*width G
  cut : ∀ z ∈ f.Z, boundary G (cluster G ε z) ≤ a*width G^2
  count : ∀ z ∈ f.Z, ((f.M z).card : ℝ) ≤ a*width G

abbrev Frame.free (f : Frame G ε) := outside G ε f.Z

/-- A vertex of the new graph is the actual set that it represents. -/
def Frame.units (f : Frame G ε) :=
  f.free.image (fun x => ({x} : Finset V)) ∪ f.Z.biUnion (fun z => (f.M z).image ends)

abbrev Frame.Node (f : Frame G ε) := ↥f.units

variable {f : Frame G ε} {z x y : V} {u v : f.Node} {i : V × V}

theorem Frame.cases (u : f.Node) :
    (∃ x ∈ f.free, u.val = {x}) ∨ ∃ z ∈ f.Z, ∃ i ∈ f.M z, u.val = ends i := by
  simpa only [units,Finset.mem_union,Finset.mem_image,Finset.mem_biUnion,eq_comm]
    using u.property

def Frame.single (f : Frame G ε) (x : V) (hx : x ∈ f.free) : f.Node :=
  ⟨{x},Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)⟩

def Frame.pair (f : Frame G ε) (z : V) (hz : z ∈ f.Z) (i : V × V) (hi : i ∈ f.M z) :
    f.Node :=
  ⟨ends i,Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)⟩

theorem Frame.card_le (u : f.Node) : u.val.card ≤ 2 := by
  rcases Frame.cases u with ⟨x,_,h⟩|⟨z,_,i,_,h⟩
  · simp [h]
  rw [h,ends]
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem Candidates.inside (h : Candidates f γ a) (hz : z ∈ f.Z) (hi : i ∈ f.M z) :
    ends i ⊆ cluster G ε z := by
  intro x hx
  have he := (h.matching z hz).inside i hi
  rcases (show x = i.1 ∨ x = i.2 by simpa [ends] using hx) with rfl|rfl
  · exact he.1
  exact he.2

theorem Candidates.locate (h : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) (hx : x ∈ u.val) (hc : x ∈ cluster G ε z) :
    ∃ i ∈ f.M z, u.val = ends i := by
  rcases Frame.cases u with ⟨w,hw,he⟩|⟨w,hw,i,hi,he⟩
  · rw [he,Finset.mem_singleton] at hx
    exact (mem_outside.mp hw z hz (hx ▸ hc)).elim
  have ew := h.centers.separate s hz hw hc (h.inside hw hi (he ▸ hx))
  subst w; exact ⟨i,hi,he⟩

theorem Candidates.unique (h : Candidates f γ a) (s : Scale ε γ)
    (hx : x ∈ u.val) (hy : x ∈ v.val) : u = v := by
  by_cases hw : x ∈ f.free
  · have he (b : f.Node) (hb : x ∈ b.val) : b.val = {x} := by
      rcases Frame.cases b with ⟨t,_,ht⟩|⟨z,hz,i,hi,ht⟩
      · rw [ht,Finset.mem_singleton] at hb
        exact hb.symm ▸ ht
      exact (mem_outside.mp hw z hz (h.inside hz hi (ht ▸ hb))).elim
    exact Subtype.ext ((he u hx).trans (he v hy).symm)
  rw [Frame.free,mem_outside] at hw
  push Not at hw
  obtain ⟨z,hz,hc⟩ := hw
  obtain ⟨i,hi,hu⟩ := h.locate s hz hx hc
  obtain ⟨j,hj,hv⟩ := h.locate s hz hy hc
  by_cases hij : i = j
  · subst j; exact Subtype.ext (hu.trans hv.symm)
  exact (Finset.disjoint_left.mp ((h.matching z hz).unique hi hj hij)
    (show x ∈ ends i from hu ▸ hx) (hv ▸ hy)).elim

end Papers.Paper01.Parts
