module

public import Papers.Paper01.Many.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

variable {U : W → Finset (Finset W)}
open Coloring


variable {i j : ↥f.Z} {S : Finset (Point X v)} {x : Point X v} {p : GraphTest (Point X v) g.Node}
variable {l : ↥g.Z} {Z : Finset g.Node}

variable {e : Point X v ≃ g.Node} {Y : Finset W} {φ : ↥X ≃ ↥Y}

omit [Fintype V] in
theorem in_class {y : g.Node} :
    y ∈ rowClass e i ↔ ∃ j, e (seat i j) = y := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_map.mp h
    obtain ⟨j,rfl⟩ := mem_seatsOf.mp hz
    exact ⟨j,he⟩
  rintro ⟨j,rfl⟩
  exact Finset.mem_map.mpr ⟨_,seat_mem ..,rfl⟩

omit [Fintype V] in
theorem class_size (e : Point X v ≃ g.Node) (i : ↥f.Z) : (rowClass e i).card = v i := by
  rw [rowClass,Finset.card_map,seatsOf_card]

omit [Fintype V] in
theorem sides (e : Point X v ≃ g.Node) (u : g.Node) :
    (∃ x : ↥X, u = e (.inl x)) ∨ ∃ i, u ∈ rowClass e i := by
  obtain ⟨z,rfl⟩ := e.surjective u
  rcases z with x|⟨i,j⟩
  · exact .inl ⟨x,rfl⟩
  exact .inr ⟨i,in_class.mpr ⟨j,rfl⟩⟩

theorem Transport.paint (h : Transport k n ε β α ξ f g T U b X O v e Y φ) :
    Painted g (rowClass e) Y := by
  refine ⟨fun _ hy => (mem_good.mp (h.clean hy)).1,?_,?_,?_,?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro y hy hv
    obtain ⟨u,hu,he⟩ := Frame.mem_lift.mp hv
    obtain ⟨j,rfl⟩ := in_class.mp hu
    obtain ⟨x,hx⟩ := φ.surjective ⟨y,hy⟩
    have hm := h.hit x
    rw [hx] at hm
    have hh := h.scene.right.unique h.scene.range.scale_right hm he
    cases e.injective hh
  · intro y hy hn
    rcases sides e (g.single y hy) with ⟨x,hx⟩|⟨i,hi⟩
    · have hm := h.hit x
      rw [← hx] at hm
      have he : (φ x).val = y := Finset.mem_singleton.mp hm
      exact False.elim (hn (he ▸ (φ x).property))
    exact ⟨i,Frame.mem_lift.mpr ⟨_,hi,Finset.mem_singleton_self y⟩⟩
  · intro i j u hi hj
    obtain ⟨t,rfl⟩ := in_class.mp hi
    obtain ⟨s,he⟩ := in_class.mp hj
    exact (Sigma.mk.inj (Sum.inr.inj (e.injective he))).1.symm
  intro i u hu w hw hn
  obtain ⟨t,rfl⟩ := in_class.mp hu
  obtain ⟨s,rfl⟩ := in_class.mp hw
  apply h.packing
  exact And.intro rfl fun he => hn (congrArg e (congrArg Sum.inr he))

theorem Transport.chosen_all (h : Transport k n ε β α ξ f g T U b X O v e Y φ) (l : ↥g.Z) :
    (chosen g (rowClass e) l).card = (g.M l.val).card := by
  have hs : g.image (cluster F ε l.val) ⊆ Finset.univ.biUnion (rowClass e) := by
    intro u hu
    rcases sides e u with ⟨x,rfl⟩|⟨i,hi⟩
    · have hc := (pair_in_part h.scene.right.toCandidates h.scene.range.scale_right hu).2
      rw [h.singleton,Finset.card_singleton] at hc
      contradiction
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  rw [chosen,Finset.inter_eq_left.mpr hs]
  exact h.scene.right.image_cluster_eq h.scene.range.scale_right l.property

end Papers.Paper01.Many
