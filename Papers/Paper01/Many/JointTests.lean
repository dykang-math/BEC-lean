module

public import Papers.Paper01.Many.LocalCounts
public import Papers.Paper01.Coloring.SeatPlacement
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

def direct (f : Frame G ε) (g : Frame F ε) (T : V → Finset (Finset V))
    (U : W → Finset (Finset W)) (X : Finset V) (v : ↥f.Z → ℕ) (b : ↥g.Z → Finset f.Node) :=
  rectangles (allSources f T X v) (g.tests U) ∪ localForward f g X v b U ∪ dynamic f T X v g

def backwards (f : Frame G ε) (g : Frame F ε) (T : V → Finset (Finset V))
    (U : W → Finset (Finset W)) (X : Finset V) (v : ↥f.Z → ℕ) (b : ↥g.Z → Finset f.Node) :=
  fromVertices g.graph (allSources f T X v) (g.tests U) ∪ localReverse f g X v b U

theorem reverse_data {A B : Type*} [Fintype A] {H : SimpleGraph A} [DecidableRel H.Adj]
    {P : Finset (Finset A)} {Q : Finset (Finset B)} {t : GraphTest A B}
    (ht : t ∈ fromVertices H Q P) :
    ∃ S ∈ Q, ∃ Z, (Z ∈ P ∨ ∃ x, Z = H.neighborFinset x) ∧ t = (Z,Sum.inl S) := by
  rcases Finset.mem_union.mp ht with ha|ha
  · obtain ⟨Z,hz,S,hs,rfl⟩ := rectangle_data ha
    exact ⟨S,hs,Z,.inl hz,rfl⟩
  obtain ⟨⟨x,S⟩,hm,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨S,(Finset.mem_product.mp hm).2,_,.inr ⟨x,rfl⟩,rfl⟩

theorem fixed_member {A B : Type*} [Fintype A] (H : SimpleGraph A) [DecidableRel H.Adj]
    {P : Finset (Finset A)} {Q : Finset (Finset B)} {S : Finset B} {Z : Finset A}
    (hz : Z ∈ P) (hs : S ∈ Q) :
    (Z,Sum.inl S) ∈ fromVertices H Q P :=
  Finset.mem_union_left _ (mem_rectangles hz hs)

theorem neighbor_member {A B : Type*} [Fintype A] (H : SimpleGraph A) [DecidableRel H.Adj]
    (P : Finset (Finset A)) {Q : Finset (Finset B)} {S : Finset B} (x : A) (hs : S ∈ Q) :
    (H.neighborFinset x,Sum.inl S) ∈ fromVertices H Q P :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,S),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,hs⟩,rfl⟩)

theorem reversed :
    Reverses g.graph (direct f g T U X v b) (backwards f g T U X v b) := by
  intro e p hp
  unfold backwards
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨S,hs,Z,hz,rfl⟩ := rectangle_data h
      apply Finset.mem_union_left
      exact fixed_member g.graph hz hs
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨S,hs,Z,hz,rfl⟩ := rectangle_data hj
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,mem_rectangles hz hs⟩)
  obtain ⟨i,j,_,hm⟩ := mem_dynamic.mp h
  obtain ⟨ha,z,_,he⟩ := mem_marks.mp hm
  rw [he]
  exact Finset.mem_union_left _ (neighbor_member g.graph (g.tests U) (e z) (mem_allSources.mpr ⟨i,ha⟩))

theorem Grid.target_size (m : Grid k n ε β α ξ f g T b X O v) (hu : Ordered g U)
    (hz : Z ∈ g.tests U) : (Z.card:ℝ) ≤ 2*width F := by
  have hh : (Z.card:ℝ) ≤ width F :=
    Nat.cast_le.mpr (hu.test_size m.scene.right.toCandidates m.scene.range.scale_right hz)
  linarith only [hh,width_pos F]

theorem Grid.enlarge (m : Grid k n ε β α ξ f g T b X O v) :
    jointCap ξ g ≤ 2*jointCap ξ g := by
  linarith only [m.scene.cap_lo,mul_pos (pow_pos m.scene.range.beta 8) (width_pos G)]

theorem Grid.direct_size (m : Grid k n ε β α ξ f g T b X O v) (hu : Ordered g U)
    (p) (hp : p ∈ direct f g T U X v b) : FitsTest (jointCap ξ g) (width F) p := by
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨S,hs,Z,hz,rfl⟩ := rectangle_data h
      exact ⟨(m.source_card hs).trans m.enlarge,m.target_size hu hz⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨S,hs,Z,hz,rfl⟩ := rectangle_data hj
    exact ⟨(m.view_bound hs).trans m.enlarge,m.target_size hu (local_in hz)⟩
  obtain ⟨i,j,_,hm⟩ := mem_dynamic.mp h
  obtain ⟨ha,z,_,he⟩ := mem_marks.mp hm
  exact ⟨(m.source_card (mem_allSources.mpr ⟨i,ha⟩)).trans m.enlarge,by rw [he]; trivial⟩

theorem Grid.back_size (m : Grid k n ε β α ξ f g T b X O v) (hu : Ordered g U)
    (p) (hp : p ∈ backwards f g T U X v b) : FitsTest (width F) (jointCap ξ g) p := by
  rcases Finset.mem_union.mp hp with h|h
  · obtain ⟨S,hs,Z,hz,rfl⟩ := reverse_data h
    refine ⟨?_,(m.source_card hs).trans m.enlarge⟩
    rcases hz with hz|⟨x,rfl⟩
    · exact m.target_size hu hz
    change ((g.graph.neighborFinset x).card:ℝ) ≤ _
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    apply ((Nat.cast_le.mpr (g.graph.degree_le_maxDegree x)).trans m.scene.right_max).trans
    linarith only [width_pos F]
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  obtain ⟨Z,hz,S,hs,rfl⟩ := rectangle_data hj
  exact ⟨m.target_size hu (local_in hz),(m.view_bound hs).trans m.enlarge⟩

end Papers.Paper01.Many
