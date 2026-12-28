module

public import Papers.Paper01.Many.RowOrders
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

theorem Grid.row_sum (m : Grid k n ε β α ξ f g T b X O v) :
    f.free.card + ((∑ i, (line O i).card) + (∑ i, v i) +
      ∑ i, (chosen f b i).card) = n := by
  have he := m.scene.left.cluster_total m.scene.range.scale_left
  rw [m.scene.card,← Finset.sum_coe_sort f.Z] at he
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact (congrArg (f.free.card + ·) (Finset.sum_congr rfl (fun i _ => m.rows i))).trans he

theorem Grid.col_sum (m : Grid k n ε β α ξ f g T b X O v) :
    Fintype.card g.Node + (∑ i, (line O i).card) + (∑ j, (b j).card) = n := by
  have he := m.scene.right.cluster_total m.scene.range.scale_right
  rw [m.scene.card',← Finset.sum_coe_sort g.Z] at he
  have hc := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => m.columns j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hc
  rw [line_count,m.scene.right.node_total m.scene.range.scale_right,
    ← Finset.sum_coe_sort g.Z (fun z => (g.M z).card)]
  omega

theorem Grid.total (m : Grid k n ε β α ξ f g T b X O v) :
    X.card + ∑ i, v i = Fintype.card g.Node := by
  have hr := m.row_sum
  have hc := m.col_sum
  have hu := painted_count m.scene.left.toCandidates m.scene.range.scale_left m.cols.paint
  omega

theorem Grid.sum_le (m : Grid k n ε β α ξ f g T b X O v) :
    ∑ i, (v i:ℝ) ≤ (Fintype.card g.Node:ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans_eq m.total)

/-- Compare with N/A via the actual average, not via the less precise estimate for N. -/
theorem Grid.normalized (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (v i:ℝ)*width F ≤ Fintype.card g.Node + 16*α*width G*width F := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => m.close i j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,nsmul_eq_mul] at hs
  have he := mul_le_mul_of_nonneg_right m.scene.rows_lo (Nat.cast_nonneg (α := ℝ) (v i))
  have ha := mul_le_mul_of_nonneg_right (m.clique_upper i)
    (mul_pos m.scene.range.alpha (width_pos F)).le
  have hb := mul_le_mul_of_nonneg_right m.scene.rows_bound
    (mul_pos m.scene.range.alpha (width_pos G)).le
  linarith only [hs,m.sum_le,he,ha,hb,m.scene.rows_bound,
    mul_le_mul_of_nonneg_right (m.scene.range.room m.scene.real_width) (width_pos F).le,
    width_pos F]

end Papers.Paper01.Many
