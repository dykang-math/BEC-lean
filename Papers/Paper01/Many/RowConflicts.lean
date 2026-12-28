module

public import Papers.Paper01.Many.RowExclusion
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

theorem Grid.crossing (m : Grid k n ε β α ξ f g T b X O v)
    (i : ↥f.Z) {r : V} (hr : r ∈ cluster G ε i.val) (x : ↥X) (hx : G.Adj r x.val) :
    Sum.inl x ∈ incident f T X v i := by
  have hh : 0 < into G x.val (cluster G ε i.val) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r,Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset ..).mpr hx.symm,hr⟩⟩)
  have hs := mem_senders.mpr ⟨mem_outside.mp (m.cols.paint.outside x.property)
    i.val i.property,hh⟩
  obtain ⟨A,ha,hm⟩ := (m.order i.val i.property).cover x.val hs
  exact mem_incident.mpr ⟨_,mem_sources.mpr (.inr ⟨A,ha,rfl⟩),
    mem_sideSet.mpr ⟨x,hm,rfl⟩⟩

theorem Grid.few_outside (m : Grid k n ε β α ξ f g T b X O v)
    (i : ↥f.Z) {r : V} (hr : r ∈ cluster G ε i.val) :
    into G r X ≤ 3*ε*width G := by
  have ht := m.scene.range.scale_left.internal (m.scene.left.centers.low i.property) hr
  have hx : X ⊆ (cluster G ε i.val)ᶜ := fun _ h => Finset.mem_compl.mpr
    (mem_outside.mp (m.cols.paint.outside h) _ i.property)
  have hh : (G.degree r:ℝ) ≤ width G :=
    Nat.cast_le.mpr ((G.degree_le_maxDegree _).trans (Nat.le_succ _))
  have hi : into G r X ≤ into G r (cluster G ε i.val)ᶜ :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) hx))
  linarith only [hh,hi,ht,into_split G r (cluster G ε i.val)]

theorem Transport.neighbor_price (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (i : ↥f.Z) {r : V} (hr : r ∈ cluster G ε i.val) (y : W)
    (hy : y ∈ fixedImage φ (G.neighborFinset r)) :
    into F y (g.lift (rowClass e i)) ≤ 2*level k := by
  obtain ⟨x,hx,rfl⟩ := mem_fixedImage.mp hy
  have he := h.crossing i hr x ((SimpleGraph.mem_neighborFinset ..).mp hx)
  have ht := h.linked i i (mem_nearRows.mpr (.inl rfl)) _
    (mem_sources.mpr (.inl rfl)) _ he
  rw [rectangle_map] at ht
  have hl := h.scene.right.lift_neighbors (h.hit x) (rowClass e i)
  rw [Finset.inter_comm (g.graph.neighborFinset _)] at hl
  apply (Nat.cast_le.mpr hl).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem Transport.forward_row (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (i : ↥f.Z) (r : V) (hr : r ∈ cluster G ε i.val) :
    hits (blocked G F φ) r (g.lift (rowClass e i)) ≤ 6*ε*level k*width G := by
  apply (blocked_hits G F φ _ _).trans
  apply (Finset.sum_le_sum (h.neighbor_price i hr)).trans
  rw [Finset.sum_const,nsmul_eq_mul,fixedImage_card]
  have hp : 0 ≤ level k := sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (h.few_outside i hr)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp)).trans_eq (by ring)

end Papers.Paper01.Many
