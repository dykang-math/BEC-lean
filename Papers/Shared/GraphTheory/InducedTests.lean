module

public import Papers.Shared.GraphTheory.EdgeCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical

variable {U V : Type*} {S A : Finset V} {T : Finset (Finset V)}

def traceSet (S A : Finset V) := Finset.univ.filter fun x : ↥S => x.val ∈ A

theorem mem_traceSet {x : ↥S} : x ∈ traceSet S A ↔ x.val ∈ A := by simp [traceSet]

theorem trace_inter [DecidableEq V] (B : Finset ↥S) (A : Finset V) :
    (B ∩ traceSet S A).image Subtype.val = B.image Subtype.val ∩ A := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hm,ha⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hm,mem_traceSet.mp ha⟩
  intro hv
  obtain ⟨hm,ha⟩ := Finset.mem_inter.mp hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hx,mem_traceSet.mpr ha⟩)

theorem trace_card [DecidableEq V] (S A : Finset V) :
    (traceSet S A).card = (A ∩ S).card := by
  have he : (traceSet S A).image Subtype.val = A ∩ S := by
    ext x
    simp [mem_traceSet,and_comm]
  rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]

theorem trace_inter_card [DecidableEq V] (B : Finset ↥S) (A : Finset V) :
    (B.image Subtype.val ∩ A).card = (B ∩ traceSet S A).card := by
  rw [← trace_inter,Finset.card_image_of_injective _ Subtype.val_injective]

theorem trace_freq [DecidableEq V] (T : Finset (Finset V)) (x : ↥S) :
    ((T.image (traceSet S)).filter fun Z => x ∈ Z).card ≤
      (T.filter fun Z => x.val ∈ Z).card := by
  apply le_trans _ (Finset.card_image_le (f := traceSet S))
  apply Finset.card_le_card
  intro Z hz
  obtain ⟨hz,hx⟩ := Finset.mem_filter.mp hz
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,mem_traceSet.mp hx⟩)

abbrev restricted (G : SimpleGraph V) (S : Finset V) : SimpleGraph ↥S :=
  G.comap Subtype.val

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem restricted_neighbors (x : ↥S) :
    (restricted G S).neighborFinset x = traceSet S (G.neighborFinset x.val) := by
  ext y
  rw [mem_traceSet,SimpleGraph.mem_neighborFinset,SimpleGraph.mem_neighborFinset]
  rfl

theorem restricted_arcs [DecidableEq V] (S A : Finset V) :
    arcs (restricted G S) (traceSet S A) (traceSet S A) = arcs G (A ∩ S) (A ∩ S) := by
  have he : (traceSet S A).image Subtype.val = A ∩ S := by
    ext x
    simp [mem_traceSet,and_comm]
  rw [← he]
  simp only [arcs,into_sum,Finset.sum_image Subtype.val_injective.injOn]
  rfl

theorem padded_degree [Fintype U] (e : V ↪ U) [DecidableRel (G.map e).Adj] :
    (G.map e).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  by_cases h : ∃ x, e x = u
  · obtain ⟨x,rfl⟩ := h
    rw [G.degree_map_apply]
    exact G.degree_le_maxDegree _
  have he : (G.map e).neighborFinset u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨x,_,_,hx,_⟩ := (SimpleGraph.map_adj e G _ _).mp
      ((SimpleGraph.mem_neighborFinset ..).mp hv)
    exact h ⟨x,hx⟩
  rw [← (G.map e).card_neighborFinset_eq_degree,he]
  exact Nat.zero_le _

end Papers.Shared.GraphCounts
