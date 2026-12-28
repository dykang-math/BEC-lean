module

public import Papers.Paper01.Many.ColumnTests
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

theorem rectangle_data {A B : Type*} {P : Finset (Finset A)} {Q : Finset (Finset B)}
    {t : GraphTest A B} (ht : t ∈ rectangles P Q) :
    ∃ S ∈ P, ∃ Z ∈ Q, t = (S,Sum.inl Z) := by
  obtain ⟨⟨S,Z⟩,hm,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨S,(Finset.mem_product.mp hm).1,Z,(Finset.mem_product.mp hm).2,rfl⟩

theorem local_in (hz : Z ∈ g.localTests U l.val) :
    Z ∈ g.tests U := Finset.mem_biUnion.mpr ⟨l.val,l.property,hz⟩

theorem Grid.forward_local (m : Grid k n ε β α ξ f g T b X O v)
    (hu : Ordered g U) (x : Point X v) :
    testOccurrences (localForward f g X v b U) x ≤ 6*D G^3 := by
  let P := Finset.univ.image (view G X v)
  have hs : localForward f g X v b U ⊆ rectangles P (g.tests U) := by
    intro p hp
    obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨A,ha,Z,hz,rfl⟩ := rectangle_data h
    obtain ⟨u,_,he⟩ := Finset.mem_image.mp ha
    exact mem_rectangles (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,he⟩) (local_in hz)
  apply (test_mono hs x).trans
  apply (rectangles_count P (g.tests U) x).trans
  apply le_trans (b := D G * (6*D G^2)) _ (le_of_eq (by ring))
  apply Nat.mul_le_mul _ (m.scene.test_count hu)
  apply le_trans _ (view_frequency x)
  apply le_of_eq
  unfold P
  congr 3

theorem Grid.reverse_local (m : Grid k n ε β α ξ f g T b X O v)
    (hu : Ordered g U) (y : g.Node) :
    testOccurrences (localReverse f g X v b U) y ≤ 2*D F^2 := by
  let L := fun j : ↥g.Z => rectangles (g.localTests U j.val) (views f X v (b j))
  let c := fun z => ((g.localTests U z).filter fun S => y ∈ S).card
  have he (j : ↥g.Z) : testOccurrences (L j) y ≤ c j.val * D F := by
    apply (rectangles_count (g.localTests U j.val) (views f X v (b j)) y).trans
    apply Nat.mul_le_mul _ (m.view_count j)
    apply le_of_eq
    unfold c
    congr 3
  have ht : ∑ j : ↥g.Z, c j.val ≤ 2*D F := by
    rw [Finset.sum_coe_sort g.Z c]
    exact hu.local_frequency m.scene.right.toCandidates m.scene.range.scale_right y
  apply le_trans _ ((Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)).trans ?_)
  · apply le_trans _ (test_biUnion Finset.univ L y)
    apply le_of_eq
    unfold localReverse L
    congr 3
    exact Subsingleton.elim _ _
  rw [← Finset.sum_mul]
  exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)

end Papers.Paper01.Many
