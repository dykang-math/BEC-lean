module

public import Papers.Paper01.Many.ColumnMass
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

theorem neighbor_weight (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (A : Finset V) :
    ∑ y ∈ A, ∑ x ∈ G.neighborFinset y, w x = ∑ x, w x * into G x A := by
  simp only [into_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro y _
  have he : G.neighborFinset y = Finset.univ.filter (fun x => G.Adj x y) := by
    ext x
    simp [G.adj_comm y]
  rw [he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : G.Adj x y <;> simp [ha,flag]

theorem blocked_mass (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (φ : ↥X ≃ ↥Y) (A : Finset V) (B : Finset W)
    (hd : Disjoint X A) :
    incidence (blocked G F φ) A B ≤
      ∑ x ∈ Aᶜ, fixedWeight F φ B x * min (into G x A) (width G) := by
  apply (Finset.sum_le_sum (s := A) (fun x _ => blocked_hits G F φ x B)).trans
  simp only [← weight_sum]
  rw [neighbor_weight]
  have he (x : V) : min (into G x A) (width G) = into G x A :=
    min_eq_left ((into_le_degree G x A).trans (Nat.cast_le.mpr
      ((G.degree_le_maxDegree x).trans (Nat.le_succ _))))
  simp only [he]
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hn
  have hx := Finset.disjoint_right.mp hd (not_not.mp (mt Finset.mem_compl.mpr hn))
  rw [fixedWeight,dite_eq_right hx,zero_mul]

theorem Transport.mass (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (i : ↥f.Z) (l : ↥g.Z) :
    incidence (blocked G F φ) (cluster G ε i.val) (cluster F ε l.val) ≤
      ε^10 * width G * width F := by
  have hd : Disjoint X (cluster G ε i.val) := Finset.disjoint_left.mpr fun _ hx =>
    mem_outside.mp (h.cols.paint.outside hx) i.val i.property
  apply (blocked_mass G F φ _ _ hd).trans
  apply (h.order.truncated_le h.scene.left.toCandidates i.property _
    (fixedWeight_nonneg F φ _) (mul_pos (pow_pos hr.pos 13) (width_pos F)).le
    (width_pos G).le (h.consecutive_cost hr i l)).trans
  have he : 2 * ε^13 ≤ ε^10 := by
    linarith only [mul_le_mul_of_nonneg_left (hr.shrink (by decide : 2 ≤ 3))
      (pow_pos hr.pos 10).le,pow_le_pow_of_le_one hr.pos.le hr.one (by decide : 10 ≤ 11),
      pow_pos hr.pos 10]
  have hl : width G + α*width G ≤ 2*width G := by
    linarith only [mul_le_of_le_one_left (width_pos G).le h.scene.range.alpha_one]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos (width_pos G) (width_pos F)).le,
    mul_le_mul_of_nonneg_left hl (mul_pos (pow_pos hr.pos 13) (width_pos F)).le]

end Papers.Paper01.Many
