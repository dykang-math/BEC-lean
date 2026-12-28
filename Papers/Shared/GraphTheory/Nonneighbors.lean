module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace Papers.Shared

open scoped Classical

/-- The count includes x if x belongs to S. -/
def miss {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (S : Finset W) :=
  (S.filter fun y => ¬ G.Adj x y).card

def hitsIn {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (S : Finset W) :=
  (S.filter (G.Adj x)).card

def commonIn {W : Type*} (G : SimpleGraph W) (U S : Finset W) :=
  S.filter fun y => ∀ x ∈ U, G.Adj y x

variable {W : Type*} {G : SimpleGraph W} [DecidableRel G.Adj]
  {x y : W} {A B U S T : Finset W} {m k : ℕ}

theorem hits_miss (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (S : Finset W) :
    hitsIn G x S + miss G x S = S.card :=
  Finset.card_filter_add_card_filter_not (G.Adj x)

theorem miss_mono (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (h : S ⊆ T) :
    miss G x S ≤ miss G x T :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem hitsIn_mono (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (h : S ⊆ T) :
    hitsIn G x S ≤ hitsIn G x T :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem miss_add (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (h : Disjoint S T) :
    miss G x S + miss G x T = miss G x (S ∪ T) := by
  unfold miss
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

theorem miss_cross (G : SimpleGraph W) [DecidableRel G.Adj] (S T : Finset W) :
    ∑ x ∈ S, miss G x T = ∑ y ∈ T, miss G y S := by
  simp only [miss, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    simp only [SimpleGraph.adj_comm]

theorem miss_compare (G : SimpleGraph W) [DecidableRel G.Adj]
    (hl : ∀ x ∈ S, k ≤ miss G x T) (hu : ∀ y ∈ T, miss G y S ≤ m) :
    S.card * k ≤ T.card * m := by
  have hh := (Finset.sum_le_sum hl).trans ((miss_cross G S T).le.trans (Finset.sum_le_sum hu))
  simpa only [Finset.sum_const,smul_eq_mul] using hh

theorem miss_univ [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) :
    G.degree x + miss G x Finset.univ = Fintype.card W := by
  have h := hits_miss G x Finset.univ
  have he : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  rwa [hitsIn,he,SimpleGraph.card_neighborFinset_eq_degree,Finset.card_univ] at h

omit [DecidableRel G.Adj] in
theorem mem_commonIn : y ∈ commonIn G U S ↔ y ∈ S ∧ ∀ x ∈ U, G.Adj y x :=
  Finset.mem_filter

theorem common_lower (G : SimpleGraph W) [DecidableRel G.Adj] (U S : Finset W) :
    S.card ≤ (commonIn G U S).card + ∑ x ∈ U, miss G x S := by
  let M (x : W) := S.filter fun y => ¬ G.Adj x y
  have hs : S ⊆ commonIn G U S ∪ U.biUnion M := by
    intro y hy
    by_cases he : ∀ x ∈ U, G.Adj y x
    · exact Finset.mem_union_left _ (mem_commonIn.mpr ⟨hy,he⟩)
    push Not at he
    obtain ⟨x,hx,hn⟩ := he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_filter.mpr ⟨hy,fun h => hn h.symm⟩⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

theorem common_lower_uniform (G : SimpleGraph W) [DecidableRel G.Adj]
    (hm : ∀ x ∈ U, miss G x S ≤ m) :
    S.card ≤ (commonIn G U S).card + U.card * m := by
  apply (common_lower G U S).trans
  exact Nat.add_le_add_left (by simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum hm) _

end Papers.Shared
