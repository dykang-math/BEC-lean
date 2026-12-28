module

public import Papers.Paper01.Many.RowClasses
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

theorem rectangle_map {A B : Type*} [DecidableEq B] (e : A ≃ B)
    (S : Finset A) (Z : Finset B) :
    rectangleHits e S Z = (S.map e.toEmbedding ∩ Z).card := by
  unfold rectangleHits
  congr 1
  ext x
  simp

theorem Choice.class_checks (c : Choice k n ε β α ξ f g T U b X O v e) :
    ClassTests g f U (level k) (rowClass e) where
  test i Z hz := by
    apply le_trans _ (c.globalTest i _ (mem_sources.mpr (.inl rfl)) Z hz)
    rw [rectangle_map,rowClass]
  adjacent i j hij y hy := by
    obtain ⟨t,rfl⟩ := in_class.mp hy
    have hs : seatsOf X v i ∈ sources f T X v i := mem_sources.mpr (.inl rfl)
    have hm : seat (X := X) i t ∈ incident f T X v i :=
      mem_incident.mpr ⟨_,hs,seat_mem ..⟩
    apply le_trans _ (c.linked j i (mem_nearRows.mpr (.inr hij.symm)) _
      (mem_sources.mpr (.inl rfl)) _ hm)
    rw [rectangle_map,rowClass]

theorem Choice.separation (c : Choice k n ε β α ξ f g T U b X O v e) (Y : Finset W) :
    Separate G F ε (chart f b X) (chart g (rowClass e) Y) := by
  rintro i j ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨hx',hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy',hy⟩ := Finset.mem_filter.mp hy
  obtain ⟨u,hu,hX⟩ := Frame.mem_lift.mp hx'
  obtain ⟨w,hw,hY⟩ := Frame.mem_lift.mp hy'
  obtain ⟨t,rfl⟩ := in_class.mp hw
  apply c.allowed (seat i t)
  exact And.intro (c.clique_pos i) ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,
    x,hX,hx⟩,y,hY,hy⟩

theorem Choice.row_ledger (c : Choice k n ε β α ξ f g T U b X O v e) :
    Ledger f g b (rowClass e) O := by
  intro i
  rw [class_size]
  exact c.rows i

theorem Transport.col_ledger (h : Transport k n ε β α ξ f g T U b X O v e Y φ) :
    Ledger g f (rowClass e) b (Function.swap O) := by
  intro l
  rw [h.chosen_all]
  exact h.columns l

end Papers.Paper01.Many
