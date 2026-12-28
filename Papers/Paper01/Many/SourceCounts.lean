module

public import Papers.Paper01.Many.RowSources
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


theorem Scene.area_nat (h : Scene k n ε β α ξ f g) :
    n ≤ 2 * D G * D F := by
  have hh := h.order_le
  unfold width at hh
  exact_mod_cast hh

theorem Scene.test_count (h : Scene k n ε β α ξ f g) (hu : Ordered g U) :
    (g.tests U).card ≤ 6 * D G ^ 2 := by
  apply hu.count (show 0 < D G from Nat.succ_pos _) _ (by have := h.columns_lt; omega)
  rw [h.card',mul_right_comm]
  exact h.area_nat

omit [Fintype V] in
theorem count_source (T : V → Finset (Finset V)) (X : Finset V) (v : ↥f.Z → ℕ)
    (i : ↥f.Z) : (sources f T X v i).card ≤ (T i.val).card + 1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)

theorem Grid.per_row (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (sources f T X v i).card ≤ 3*D G := by
  have hh := (count_source T X v i).trans
    (Nat.add_le_add_right (m.order.local_count m.scene.left.toCandidates m.scene.range.scale_left
      i.property) 1)
  have hg : 0 < D G := Nat.succ_pos _
  omega

theorem Grid.source_vertices (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (incident f T X v i).card ≤ 6 * D G ^ 2 := by
  apply (Finset.card_biUnion_le_card_mul (sources f T X v i) id (2*D G) ?_).trans
    ((Nat.mul_le_mul_right _ (m.per_row i)).trans_eq (by ring))
  intro S hs
  have h := (m.source_card (mem_allSources.mpr ⟨i,hs⟩)).trans m.scene.cap_hi
  unfold width at h
  change S.card ≤ _
  exact_mod_cast h

theorem Grid.source_occ (m : Grid k n ε β α ξ f g T b X O v) (x : Point X v) :
    ((allSources f T X v).filter fun S => x ∈ S).card ≤ 3 * D G ^ 2 := by
  have hs : (allSources f T X v).filter (fun S => x ∈ S) ⊆
      (inRows f T X v x).biUnion (sources f T X v) := by
    intro S hs
    obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hs
    obtain ⟨i,hi⟩ := mem_allSources.mp ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,mem_incident.mpr ⟨S,hi,hx⟩⟩,hi⟩
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => m.per_row i)).trans
  exact (Nat.mul_le_mul_right _ (m.incidence x)).trans_eq (by ring)

theorem Grid.all_count (m : Grid k n ε β α ξ f g T b X O v) :
    (allSources f T X v).card ≤ 8 * D F ^ 2 := by
  have hh : Fintype.card V ≤ 2 * D G * D F := m.scene.card.trans_le m.scene.area_nat
  have he : f.Z.card ≤ 2 * D F := by
    have h := m.scene.rows_bound
    unfold width at h
    exact_mod_cast h
  apply (Finset.card_biUnion_le_card_mul Finset.univ (sources f T X v) (4*D F) ?_).trans
  · rw [Finset.card_univ,Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ he).trans_eq (by ring)
  intro i _
  have hf : 0 < D F := Nat.succ_pos _
  have := m.order.local_small hf hh i.property
  apply (count_source T X v i).trans
  omega

end Papers.Paper01.Many
