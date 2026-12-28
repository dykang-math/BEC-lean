module

public import Papers.Paper01.KimLiu.ClusterCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Regular
variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {R : SimpleGraph I} {U : I → Finset W}
  {X S A D : Finset V} {i : I} {x y z : V}
  {d n m k c a r t M K J Z : ℕ} {δ ε η p e γ : ℝ} {f : V → I}

variable {L : V → Finset W} {B : Finset W} {C : Finset I}

/-- Each prescribed neighbor can exclude at most hostMiss vertices. -/
def Eligible (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (L : V → Finset W) (d n : ℕ) : Prop :=
  ∀ x ∈ anchors H S, (Finset.univ \ L x).card ≤ (H.neighborFinset x ∩ S).card * hostMiss d n

def poor (U : I → Finset W) (B : Finset W) (c : ℕ) (p : ℝ) :=
  Finset.univ.filter fun i => ((U i ∩ B).card:ℝ) < p*c

theorem poor_loss (s : Regular.System G U c ε η) (i : I) (hi : i ∈ poor U B c p) :
    (1-p)*c ≤ ((U i \ B).card:ℝ) := by
  have ht := (Finset.mem_filter.mp hi).2
  have hh := Finset.card_sdiff_add_card_inter (U i) B
  have he : ((U i \ B).card:ℝ) + ((U i ∩ B).card:ℝ) = (U i).card :=
    by exact_mod_cast hh
  linarith only [he,ht,Nat.cast_le (α:=ℝ) |>.mpr (s.size i).1]

theorem ClusterRoom.poor_bound (h : ClusterRoom n d (Fintype.card I) c δ p)
    (s : Regular.System G U c ε η) (hb : (Finset.univ \ B).card ≤ a*hostMiss d n) :
    (poor U B c p).card ≤ a*clusterMiss d (Fintype.card I) p := by
  have hp := h.pos
  apply h.charge (b := 0) (by positivity)
  rw [sub_zero]
  let T := poor U B c p
  have hs : T.biUnion (fun i => U i \ B) ⊆ Finset.univ \ B := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
  have hd : (T : Set I).PairwiseDisjoint (fun i => U i \ B) :=
    fun _ _ _ _ hne => (s.disjoint _ _ hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hh := (Finset.card_le_card hs).trans hb
  rw [Finset.card_biUnion hd] at hh
  have ht := Finset.sum_le_sum (s := T) (fun i hi => poor_loss s i hi)
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at ht
  exact ht.trans (by exact_mod_cast hh)

omit [Fintype W] in
theorem candidate_size (hi : i ∉ poor U B c p) : p*c ≤ ((U i ∩ B).card:ℝ) :=
  le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

end Papers.Paper01.KimLiu
