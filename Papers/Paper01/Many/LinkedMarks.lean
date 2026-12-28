module

public import Papers.Paper01.Many.SourceCounts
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

def nearRows (f : Frame G ε) (i : ↥f.Z) := insert i (f.links.neighborFinset i)

def marks (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (g : Frame F ε) (i j : ↥f.Z) : Finset (GraphTest (Point X v) g.Node) :=
  (sources f T X v i ×ˢ incident f T X v j).image fun q => (q.1,.inr q.2)

def dynamic (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (g : Frame F ε) :=
  Finset.univ.biUnion fun i => (nearRows f i).biUnion (marks f T X v g i)

theorem mem_nearRows : j ∈ nearRows f i ↔ j = i ∨ f.links.Adj i j := by
  rw [nearRows,Finset.mem_insert,SimpleGraph.mem_neighborFinset]

theorem nearRows_symm (h : j ∈ nearRows f i) : i ∈ nearRows f j :=
  mem_nearRows.mpr ((mem_nearRows.mp h).imp Eq.symm SimpleGraph.Adj.symm)

omit [Fintype V] in
theorem mem_marks :
    p ∈ marks f T X v g i j ↔ p.1 ∈ sources f T X v i ∧
      ∃ z ∈ incident f T X v j, p.2 = Sum.inr z := by
  constructor
  · intro h
    obtain ⟨⟨A,z⟩,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_product.mp ha).1,z,(Finset.mem_product.mp ha).2,rfl⟩
  rintro ⟨ha,z,hz,he⟩
  exact Finset.mem_image.mpr ⟨(p.1,z),Finset.mem_product.mpr ⟨ha,hz⟩,
    by simp only [← he,Prod.mk.eta]⟩

theorem mem_dynamic :
    p ∈ dynamic f T X v g ↔ ∃ i, ∃ j ∈ nearRows f i, p ∈ marks f T X v g i j := by
  simp only [dynamic,Finset.mem_biUnion,Finset.mem_univ,true_and]

theorem Grid.near_count (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (nearRows f i).card ≤ 3 * D G ^ 2 := by
  apply (Finset.card_insert_le ..).trans
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  have := m.scene.left.link_degree m.scene.range.scale_left i
  have hp := pow_pos (show 0 < D G from Nat.succ_pos _) 2
  omega

theorem Grid.pair_count (m : Grid k n ε β α ξ f g T b X O v) (i j : ↥f.Z) :
    (marks f T X v g i j).card ≤ 18 * D G ^ 3 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product]
  exact (Nat.mul_le_mul (m.per_row i) (m.source_vertices j)).trans_eq (by ring)

def around (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (g : Frame F ε) (i : ↥f.Z) :=
  (nearRows f i).biUnion fun j => marks f T X v g i j ∪ marks f T X v g j i

theorem Grid.around_count (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (around f T X v g i).card ≤ 108 * D G ^ 5 := by
  rw [around]
  apply (Finset.card_biUnion_le_card_mul _ _ (36 * D G ^ 3) ?_).trans
    ((Nat.mul_le_mul_right _ (m.near_count i)).trans_eq (by ring))
  intro j _
  apply (Finset.card_union_le ..).trans
  exact (Nat.add_le_add (m.pair_count i j) (m.pair_count j i)).trans_eq (by ring)

theorem test_cover {Y Z : Type*} {L H : Finset (GraphTest Y Z)} {y : Y}
    (hh : ∀ p ∈ L, y ∈ p.1 ∨ p.2 = Sum.inr y → p ∈ H) :
    testOccurrences L y ≤ H.card := by
  exact Finset.card_le_card fun p hp => hh p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

theorem Grid.dynamic_count (m : Grid k n ε β α ξ f g T b X O v) (x : Point X v) :
    testOccurrences (dynamic f T X v g) x ≤ 108 * D G ^ 6 := by
  apply (test_cover (H := (inRows f T X v x).biUnion (around f T X v g)) ?_).trans
  · apply (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => m.around_count i)).trans
    exact (Nat.mul_le_mul_right _ (m.incidence x)).trans_eq (by ring)
  intro p hd hx
  obtain ⟨i,j,hj,hm⟩ := mem_dynamic.mp hd
  obtain ⟨hs,z,hz,he⟩ := mem_marks.mp hm
  rcases hx with hx|hx
  · have hi : x ∈ incident f T X v i := mem_incident.mpr ⟨p.1,hs,hx⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
      Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_left _ hm⟩⟩
  cases Sum.inr.inj (he.symm.trans hx)
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,
    Finset.mem_biUnion.mpr ⟨i,nearRows_symm hj,Finset.mem_union_right _ hm⟩⟩

end Papers.Paper01.Many
