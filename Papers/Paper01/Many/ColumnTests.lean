module

public import Papers.Paper01.Many.LinkedMarks
public import Papers.Paper01.Coloring.FixedRectangles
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

theorem test_mono {A B : Type*} {H L : Finset (GraphTest A B)} (hs : H ⊆ L) (z : A) :
    testOccurrences H z ≤ testOccurrences L z :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

theorem test_biUnion {A B J : Type*} (I : Finset J) (L : J → Finset (GraphTest A B)) (z : A) :
    testOccurrences (I.biUnion L) z ≤ ∑ j ∈ I, testOccurrences (L j) z := by
  unfold testOccurrences
  rw [Finset.filter_biUnion]
  exact Finset.card_biUnion_le

def view (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {I : Type*} (v : I → ℕ)
    (u : V) := sideSet X v (G.neighborFinset u)

def views (f : Frame G ε) (X : Finset V) (v : ↥f.Z → ℕ)
    (B : Finset f.Node) := (f.lift B).image (view G X v)

def localForward (f : Frame G ε) (g : Frame F ε) (X : Finset V) (v : ↥f.Z → ℕ)
    (b : ↥g.Z → Finset f.Node) (U : W → Finset (Finset W)) :=
  Finset.univ.biUnion fun j : ↥g.Z => rectangles (views f X v (b j)) (g.localTests U j.val)

def localReverse (f : Frame G ε) (g : Frame F ε) (X : Finset V) (v : ↥f.Z → ℕ)
    (b : ↥g.Z → Finset f.Node) (U : W → Finset (Finset W)) :=
  Finset.univ.biUnion fun j : ↥g.Z => rectangles (g.localTests U j.val) (views f X v (b j))

theorem Grid.view_bound (m : Grid k n ε β α ξ f g T b X O v)
    (hs : S ∈ views f X v (b l)) : (S.card:ℝ) ≤ jointCap ξ g := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a,_,ha⟩ := Frame.mem_lift.mp hu
  rw [view,sideSet_card]
  exact m.local_degree ha

theorem Grid.lift_size (m : Grid k n ε β α ξ f g T b X O v) (l : ↥g.Z) :
    ((f.lift (b l)).card:ℝ) ≤ 10*α*width F := by
  have he := (Nat.cast_le (α := ℝ)).mpr (f.lift_card (b l))
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  linarith only [he,(m.cols.sizes l).2]

theorem Grid.view_count (m : Grid k n ε β α ξ f g T b X O v) (l : ↥g.Z) :
    (views f X v (b l)).card ≤ D F := by
  apply Finset.card_image_le.trans
  apply (Nat.cast_le (α := ℝ)).mp
  apply (m.lift_size l).trans
  change _ ≤ width F
  exact mul_le_of_le_one_left (width_pos F).le (by linarith only [m.scene.range.alpha_small])

theorem view_frequency (x : Point X v) :
    (((Finset.univ.image (view G X v)).filter fun S => x ∈ S).card) ≤ D G := by
  rcases x with x|⟨i,j⟩
  · apply (Finset.card_le_card (t := (G.neighborFinset x.val).image (view G X v)) ?_).trans
    · apply Finset.card_image_le.trans
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree _).trans (Nat.le_succ _)
    intro S hs
    obtain ⟨hu,hx⟩ := Finset.mem_filter.mp hs
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,he⟩ := mem_sideSet.mp hx
    cases Sum.inl.inj he
    exact Finset.mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset ..).mpr
      ((SimpleGraph.mem_neighborFinset ..).mp hy).symm)
  have he : (Finset.univ.image (view G X v)).filter
      (fun S => (Sum.inr ⟨i,j⟩ : Point X v) ∈ S) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun S hs => ?_
    obtain ⟨hu,hx⟩ := Finset.mem_filter.mp hs
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_,_,he⟩ := mem_sideSet.mp hx
    cases he
  rw [he,Finset.card_empty]
  exact Nat.zero_le _

end Papers.Paper01.Many
