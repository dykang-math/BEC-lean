module

public import Papers.Paper01.Parts.Clusters

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

def eligible (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) :=
  Finset.univ.filter fun z => vertexDeficit G z < γ

/-- Select a minimum-deficit vertex, remove the entire part and continue.
Any minimizer may be used. -/
inductive Greedy (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    Finset V → Finset V → Prop where
  | done : Greedy G ε ∅ ∅
  | choose {S Z : Finset V} {z : V} (hz : z ∈ S)
      (least : ∀ y ∈ S, vertexDeficit G z ≤ vertexDeficit G y)
      (next : Greedy G ε (S \ cluster G ε z) Z) :
      Greedy G ε S (insert z Z)

abbrev Centers (G : SimpleGraph V) [DecidableRel G.Adj] (ε γ : ℝ) (Z : Finset V) :=
  Greedy G ε (eligible G γ) Z

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (Z : Finset V) :=
  (Z.biUnion (cluster G ε))ᶜ

theorem Scale.greedy (h : Scale ε γ) (hs : S ⊆ eligible G γ) :
    ∃ Z, Greedy G ε S Z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · subst S; exact ⟨∅,.done⟩
    obtain ⟨z,hz,hl⟩ := Finset.exists_min_image S (vertexDeficit G) he
    have hc := h.center (Finset.mem_filter.mp (hs hz)).2
    have ht : S \ cluster G ε z ⊂ S :=
      ⟨Finset.sdiff_subset, fun hn => (Finset.mem_sdiff.mp (hn hz)).2 hc⟩
    obtain ⟨Z,hg⟩ := ih _ ht (ht.1.trans hs)
    exact ⟨_,.choose hz hl hg⟩

theorem Greedy.sub (g : Greedy G ε S Z) : Z ⊆ S := by
  induction g with
  | done => exact Finset.Subset.refl _
  | choose hz _ _ ih => exact Finset.insert_subset hz (ih.trans Finset.sdiff_subset)

theorem Greedy.disjoint (g : Greedy G ε S Z) (h : Scale ε γ) (hs : S ⊆ eligible G γ) :
    ∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → Disjoint (cluster G ε z) (cluster G ε y) := by
  induction g with
  | done => simp
  | @choose S Z z hz _ next ih =>
    have hh (y : V) (hy : y ∈ Z) : Disjoint (cluster G ε z) (cluster G ε y) := by
      obtain ⟨hy,hc⟩ := Finset.mem_sdiff.mp (next.sub hy)
      exact Finset.disjoint_left.mpr fun _ hu hv =>
        hc (h.meet (Finset.mem_filter.mp (hs hz)).2 (Finset.mem_filter.mp (hs hy)).2 hu hv)
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with he|hx'
    · subst x
      exact hh y ((Finset.mem_insert.mp hy).resolve_left hne.symm)
    rcases Finset.mem_insert.mp hy with he|hy'
    · subst y; exact (hh x hx').symm
    exact ih (Finset.sdiff_subset.trans hs) x hx' y hy' hne

theorem Greedy.cover (g : Greedy G ε S Z) (hx : x ∈ S) :
    ∃ z ∈ Z, x ∈ cluster G ε z ∧ vertexDeficit G z ≤ vertexDeficit G x := by
  induction g with
  | done => exact (Finset.notMem_empty _ hx).elim
  | @choose S Z z _ hl _ ih =>
    by_cases he : x ∈ cluster G ε z
    · exact ⟨z,Finset.mem_insert_self ..,he,hl x hx⟩
    obtain ⟨y,hy,hm⟩ := ih (Finset.mem_sdiff.mpr ⟨hx,he⟩)
    exact ⟨y,Finset.mem_insert_of_mem hy,hm⟩

end Papers.Paper01.Parts
