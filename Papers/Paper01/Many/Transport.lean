module

public import Papers.Paper01.Many.JointChoice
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

/-- Images of the cliques are the new color classes. -/
def rowClass (e : Point X v ≃ g.Node) (i : ↥f.Z) :=
  (seatsOf X v i).map e.toEmbedding

/-- The same joint choice now records the images of its singleton units as vertices. -/
structure Transport (k n : ℕ) (ε β α ξ : ℝ) {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : SimpleGraph W} [DecidableRel F.Adj] (f : Frame G ε) (g : Frame F ε)
    (T : V → Finset (Finset V)) (U : W → Finset (Finset W))
    (b : ↥g.Z → Finset f.Node) (X : Finset V) (O : ↥f.Z → ↥g.Z → Prop)
    (v : ↥f.Z → ℕ) (e : Point X v ≃ g.Node) (Y : Finset W) (φ : ↥X ≃ ↥Y) : Prop
    extends Choice k n ε β α ξ f g T U b X O v e where
  clean : Y ⊆ good ξ g
  singleton : ∀ x : ↥X, (e (.inl x)).val = {(φ x).val}

theorem Choice.transport (c : Choice k n ε β α ξ f g T U b X O v e) :
    ∃ (Y : Finset W) (φ : ↥X ≃ ↥Y), Transport k n ε β α ξ f g T U b X O v e Y φ := by
  have hh (x : ↥X) : ∃ y ∈ good ξ g, (e (.inl x)).val = {y} := by
    have ha : e (.inl x) ∈ allowedUnits ξ g := not_not.mp (c.allowed (.inl x))
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp ha
    exact ⟨y.val,y.property,congrArg Subtype.val hy.symm⟩
  choose w hw he using hh
  have hi : Function.Injective w := by
    intro x y hxy
    have hu : e (.inl x) = e (.inl y) := Subtype.ext (by rw [he,he,hxy])
    exact Sum.inl.inj (e.injective hu)
  let Y := Finset.univ.image w
  let u : ↥X → ↥Y := fun x => ⟨w x,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have hb : Function.Bijective u := by
    refine ⟨fun x y he => hi (congrArg Subtype.val he),fun y => ?_⟩
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp y.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨Y,Equiv.ofBijective u hb,c,?_,he⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  exact hw x

theorem Transport.hit (h : Transport k n ε β α ξ f g T U b X O v e Y φ) (x : ↥X) :
    (φ x).val ∈ (e (.inl x)).val := by
  rw [h.singleton]
  exact Finset.mem_singleton_self _

theorem Transport.prior (h : Transport k n ε β α ξ f g T U b X O v e Y φ) :
    Partial G F φ :=
  fun x y hxy hy => h.packing (.inl x) (.inl y) hxy
    (h.scene.right.edge (h.hit x) (h.hit y) hy)

end Papers.Paper01.Many
