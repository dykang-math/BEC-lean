module

public import Papers.Paper01.Many.FixedImages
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

theorem Transport.good_degree (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    {y : W} (hy : y ∈ Y) : into F y (insideParts g) ≤ ε^30 * width F := by
  apply (mem_good.mp (h.clean hy)).2.trans
  exact mul_le_mul_of_nonneg_right ((h.scene.range.xi_beta.trans h.scene.range.upper).trans
    (pow_le_pow_of_le_one h.scene.range.pos.le h.scene.range.one (by decide))) (width_pos F).le

theorem Transport.image_light (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (l : ↥g.Z) {y : W} (hy : y ∈ Y) :
    into F y (cluster F ε l.val) ≤ ε^15 * width F := by
  have hl : cluster F ε l.val ⊆ insideParts g :=
    fun _ hm => Finset.mem_biUnion.mpr ⟨l.val,l.property,hm⟩
  apply le_trans _ ((h.good_degree hy).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h.scene.range.pos.le h.scene.range.one (by decide : 15 ≤ 30))
    (width_pos F).le))
  exact Nat.cast_le.mpr (Finset.card_le_card
    (Finset.inter_subset_inter (Finset.Subset.refl _) hl))

theorem Transport.column_arcs (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (l : ↥g.Z)
    (ht : ∀ Z ∈ g.localTests U l.val,
      (rectangleHits e (sideSet X v A) Z:ℝ) ≤ level k) :
    arcs F (fixedImage φ A) (cluster F ε l.val) ≤ ε^13*width F := by
  apply h.sorted.light_test (I := (sideSet X v A).map e.toEmbedding) h.scene.right.toCandidates
    h.scene.range.scale_right hr l.property
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_fixedImage.mp hy
    have he : Sum.inl x ∈ sideSet X v A := mem_sideSet.mpr ⟨x,hx,rfl⟩
    exact Frame.mem_lift.mpr ⟨_,Finset.mem_map.mpr ⟨_,he,rfl⟩,h.hit x⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_fixedImage.mp hy
    exact h.image_light l (φ x).property
  intro Z hz
  rw [← rectangle_map]
  exact ht _ hz

theorem Transport.column_cost (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (l : ↥g.Z) (y : V) (hy : y ∈ f.lift (b l)) :
    hits (blocked G F φ) y (cluster F ε l.val) ≤ ε^13 * width F :=
  (blocked_hits G F φ y _).trans (h.column_arcs hr l (h.localTest l y hy))

theorem Transport.consecutive_cost (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (i : ↥f.Z) (l : ↥g.Z) (A : Finset V) (ha : A ∈ T i.val) :
    ∑ x ∈ A, fixedWeight F φ (cluster F ε l.val) x ≤ ε^13 * width F := by
  rw [weight_sum]
  apply h.column_arcs hr
  intro Z hz
  exact h.globalTest i _ (mem_sources.mpr (.inr ⟨A,ha,rfl⟩)) _ (local_in hz)

end Papers.Paper01.Many
