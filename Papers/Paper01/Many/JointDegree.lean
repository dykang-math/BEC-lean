module

public import Papers.Paper01.Many.JointCap
public import Papers.Shared.GraphTheory.JointSpace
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

theorem Grid.joint_order (m : Grid k n ε β α ξ f g T b X O v) :
    Fintype.card (Point X v) = Fintype.card g.Node := (point_card X v).trans m.total

theorem Grid.singleton_card (m : Grid k n ε β α ξ f g T b X O v) (U : Finset V) :
    (U ∩ X).card ≤ (f.image U ∩ f.image X).card := by
  have hh : U ∩ X ⊆ f.free := Finset.inter_subset_right.trans m.cols.paint.outside
  rw [← image_free_card m.scene.left.toCandidates m.scene.range.scale_left hh]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨x,hx,hm⟩ := Frame.mem_image.mp ha
  obtain ⟨hu,hX⟩ := Finset.mem_inter.mp hm
  exact Finset.mem_inter.mpr ⟨Frame.mem_image.mpr ⟨x,hx,hu⟩,Frame.mem_image.mpr ⟨x,hx,hX⟩⟩

theorem Grid.local_degree (m : Grid k n ε β α ξ f g T b X O v)
    {x : V} {u : f.Node} (hx : x ∈ u.val) :
    into G x X ≤ jointCap ξ g := by
  apply le_trans _ (m.remaining (watched_neighbor T u))
  exact Nat.cast_le.mpr ((m.singleton_card _).trans
    (Finset.card_le_card (Finset.inter_subset_inter
      (m.scene.left.image_neighbors hx) (Finset.Subset.refl _))))

theorem Grid.clique_degree (m : Grid k n ε β α ξ f g T b X O v) (z : Point X v) :
    ((joint G X v).degree z:ℝ) ≤ jointCap ξ g := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases z with x|⟨i,j⟩
  · rw [side_neighbors,sideSet_card]
    exact m.local_degree (u := f.single x.val (m.cols.paint.outside x.property))
      (Finset.mem_singleton_self _)
  apply le_trans _ (m.clique_cap i)
  exact Nat.cast_le.mpr ((Finset.card_le_card (seat_neighbors (X := X) G j)).trans_eq
    (seatsOf_card ..))

theorem Grid.joint_max (m : Grid k n ε β α ξ f g T b X O v) :
    ((joint G X v).maxDegree:ℝ) ≤ jointCap ξ g := by
  have hb := m.scene.cap_lo
  have hp : 0 ≤ jointCap ξ g :=
    (mul_pos (pow_pos m.scene.range.beta 8) (width_pos G)).le.trans hb
  apply le_trans _ (Nat.floor_le hp)
  apply Nat.cast_le.mpr
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  exact fun z => Nat.le_floor (m.clique_degree z)

theorem Scene.right_max (h : Scene k n ε β α ξ f g) :
    (g.graph.maxDegree:ℝ) ≤ width F := by
  apply Nat.cast_le.mpr
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  have he := (h.right.unit_bounds h.range.scale_right).degree u
  exact Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans he)

end Papers.Paper01.Many
