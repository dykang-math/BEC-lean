module

public import Papers.Paper01.Many.JointPacking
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


/-- Clique and the traces of the consecutive batches for one row. -/
def sources (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (i : ↥f.Z) : Finset (Finset (Point X v)) :=
  insert (seatsOf X v i) ((T i.val).image (sideSet X v))

def allSources (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V)
    (v : ↥f.Z → ℕ) : Finset (Finset (Point X v)) :=
  Finset.univ.biUnion (sources f T X v)

def incident (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (i : ↥f.Z) := (sources f T X v i).biUnion id

def inRows (f : Frame G ε) (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (x : Point X v) := Finset.univ.filter fun i => x ∈ incident f T X v i

omit [Fintype V] in
theorem mem_sources {A : Finset (Point X v)} {i : ↥f.Z} :
    A ∈ sources f T X v i ↔ A = seatsOf X v i ∨ ∃ S ∈ T i.val, sideSet X v S = A :=
  Finset.mem_insert.trans (or_congr_right Finset.mem_image)

omit [Fintype V] in
theorem mem_allSources {A : Finset (Point X v)} :
    A ∈ allSources f T X v ↔ ∃ i, A ∈ sources f T X v i := by
  simp only [allSources,Finset.mem_biUnion,Finset.mem_univ,true_and]

omit [Fintype V] in
theorem mem_incident {x : Point X v} {i : ↥f.Z} :
    x ∈ incident f T X v i ↔ ∃ A ∈ sources f T X v i, x ∈ A :=
  Finset.mem_biUnion

theorem Grid.source_card (m : Grid k n ε β α ξ f g T b X O v)
    {A : Finset (Point X v)} (ha : A ∈ allSources f T X v) :
    (A.card:ℝ) ≤ jointCap ξ g := by
  obtain ⟨i,hi⟩ := mem_allSources.mp ha
  rcases mem_sources.mp hi with rfl|⟨S,hs,rfl⟩
  · rw [seatsOf_card]
    exact m.clique_cap i
  rw [sideSet_card]
  apply (Nat.cast_le.mpr (m.singleton_card S)).trans
  by_cases he : f.image S = ∅
  · rw [he,Finset.empty_inter,Finset.card_empty,Nat.cast_zero]
    exact (mul_pos (pow_pos m.scene.range.beta _) (width_pos G)).le.trans m.scene.cap_lo
  exact m.remaining (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨i.val,i.property,Finset.mem_erase.mpr ⟨he,Finset.mem_image_of_mem _ hs⟩⟩))

theorem Grid.incidence (m : Grid k n ε β α ξ f g T b X O v) (x : Point X v) :
    (inRows f T X v x).card ≤ D G := by
  rcases x with x|⟨i,j⟩
  · apply le_trans _ ((m.scene.left.contacts_le m.scene.range.scale_left x.val).trans
      ((G.degree_le_maxDegree _).trans (Nat.le_succ _)))
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    obtain ⟨A,hA,hx⟩ := mem_incident.mp (Finset.mem_filter.mp hi).2
    rcases mem_sources.mp hA with rfl|⟨S,hs,rfl⟩
    · obtain ⟨_,he⟩ := mem_seatsOf.mp hx
      cases he
    obtain ⟨y,hy,he⟩ := mem_sideSet.mp hx
    cases Sum.inl.inj he
    exact Finset.mem_filter.mpr ⟨i.property,
      (mem_senders.mp ((m.order i.val i.property).inside S hs hy)).2⟩
  apply le_trans (b := ({i} : Finset ↥f.Z).card) _ (by rw [Finset.card_singleton]; exact Nat.succ_pos _)
  apply Finset.card_le_card
  intro l hl
  obtain ⟨A,hA,hx⟩ := mem_incident.mp (Finset.mem_filter.mp hl).2
  rcases mem_sources.mp hA with rfl|⟨S,_,rfl⟩
  · obtain ⟨_,he⟩ := mem_seatsOf.mp hx
    exact Finset.mem_singleton.mpr (Sigma.mk.inj (Sum.inr.inj he)).1.symm
  obtain ⟨_,_,he⟩ := mem_sideSet.mp hx
  cases he

end Papers.Paper01.Many
