module

public import Papers.Paper01.Many.ConflictMass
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

open Papers.Shared.PermutationStats

variable {A : Finset V} {B : Finset W}

variable {y : W} {t : Fin (v i)}

omit [Fintype V] [Fintype W] in
theorem image_sub (φ : ↥X ≃ ↥Y) (A : Finset V) : fixedImage φ A ⊆ Y := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_fixedImage.mp hy
  exact (φ x).property

theorem Transport.preimage_edge (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hy : y ∈ (e (seat i t)).val) (x : ↥X)
    (hx : x.val ∈ fixedImage φ.symm (F.neighborFinset y)) :
    g.graph.Adj (e (seat i t)) (e (.inl x)) := by
  obtain ⟨z,hz,he⟩ := mem_fixedImage.mp hx
  obtain rfl : φ.symm z = x := Subtype.ext he
  apply h.scene.right.edge hy (h.hit _)
  rw [Equiv.apply_symm_apply]
  exact (SimpleGraph.mem_neighborFinset ..).mp hz

theorem Transport.preimage_light (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hy : y ∈ (e (seat i t)).val) (x : V)
    (hx : x ∈ fixedImage φ.symm (F.neighborFinset y)) :
    into G x (cluster G ε i.val) ≤ ε^15*width G := by
  let a : ↥X := ⟨x,image_sub _ _ hx⟩
  apply le_of_not_gt
  intro hh
  have hm : Sum.inl a ∈ extraFans f X v (seat i t) := fan_iff.mpr hh
  exact h.extra _ _ (Papers.Shared.adj_of_listed (fan_clear f X v _) hm)
    (h.preimage_edge hy a hx)

theorem Transport.preimage_test (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hy : y ∈ (e (seat i t)).val) (A : Finset V) (ha : A ∈ T i.val) :
    ((A ∩ fixedImage φ.symm (F.neighborFinset y)).card:ℝ) ≤ level k := by
  let I := fixedImage φ.symm (F.neighborFinset y)
  have hm : seat (X := X) i t ∈ incident f T X v i :=
    mem_incident.mpr ⟨_,mem_sources.mpr (.inl rfl),seat_mem ..⟩
  have hh := h.linked i i (mem_nearRows.mpr (.inl rfl)) _
    (mem_sources.mpr (.inr ⟨A,ha,rfl⟩)) _ hm
  rw [rectangle_map] at hh
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  have he : ((sideSet X v (A ∩ I)).map e.toEmbedding).card = (A ∩ I).card := by
    rw [Finset.card_map,sideSet_card,Finset.inter_eq_left.mpr
      (Finset.inter_subset_right.trans (image_sub φ.symm _))]
  rw [← show ((sideSet X v (A ∩ I)).map e.toEmbedding).card =
    (A ∩ fixedImage φ.symm (F.neighborFinset y)).card from he]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_sideSet.mp hz
  obtain ⟨ha',hi⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr
    ⟨_,mem_sideSet.mpr ⟨x,ha',rfl⟩,rfl⟩,(SimpleGraph.mem_neighborFinset ..).mpr
      (h.preimage_edge hy x hi)⟩

theorem Transport.reverse_row (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (i : ↥f.Z) (y : W) (hy : y ∈ g.lift (rowClass e i)) :
    hits (Function.swap (blocked G F φ)) y (cluster G ε i.val) ≤ ε^13*width G := by
  obtain ⟨u,hu,hy⟩ := Frame.mem_lift.mp hy
  obtain ⟨j,rfl⟩ := in_class.mp hu
  apply (blocked_hits_rev ..).trans
  refine h.order.light_sum h.scene.left.toCandidates hr i.property ?_
    (h.preimage_light hy) ?_
  · exact fun _ hx => Finset.mem_compl.mpr (mem_outside.mp
      (h.cols.paint.outside (image_sub _ _ hx)) _ i.property)
  intro A ha
  exact (h.preimage_test hy A ha).trans (by linarith only [hr.test])

end Papers.Paper01.Many
