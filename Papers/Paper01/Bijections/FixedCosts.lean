module

public import Papers.Paper01.Bijections.ResourceCosts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {φ : ↥A.fixed ≃ ↥B.fixed} {R : V → W → Prop}

theorem Ready.old_left (h : Ready G F ε T A B φ C) (he : Room ε T) :
    SmallCost G ε A B C (oldCost G F ε A B (blocked G F φ)) (26*Real.sqrt ε) := by
  by_cases hx : A.fixed.Nonempty
  · have hh : Rectangles G F ε A B (blocked G F φ) := ⟨(h.fixed hx).rows,(h.fixed hx).mass⟩
    refine hh.small h.rows h.cols he fun i x _ => ?_
    have he' := he.pos
    have hw := width_pos G
    have hw' := width_pos F
    apply (h.cols.divided.old_cells (i := i) (S := line C i)
      (by positivity : 0 ≤ 4/(ε*width G)) (by positivity : 0 ≤ 4/(ε*width F)) x (blocked G F φ)
      (fun _ hj => h.rows.fee_le he (Finset.inl_mem_disjSum.mpr hj))
      (fun _ hj => h.cols.price_cell he (mem_line.mp hj))).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((h.fixed hx).low he x)
      (by positivity : 0 ≤ 4/(ε*width F))) (by positivity : 0 ≤ 4/(ε*width G))).trans
    exact (cross_product he hw hw').trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  apply empty_cost
  intro x y hh
  exact hx ⟨_,hh.choose.property⟩

theorem Ready.old_right (h : Ready G F ε T A B φ C) (he : Room ε T) :
    SmallCost F ε B A (Function.swap C) (oldCost F G ε B A (blocked F G φ.symm))
      (26*Real.sqrt ε) := by
  by_cases hx : A.fixed.Nonempty
  · have hh : Rectangles F G ε B A (blocked F G φ.symm) := by
      rw [show blocked F G φ.symm = Function.swap (blocked G F φ) by
        funext y x; exact propext (blocked_swap φ)]
      exact Rectangles.flip (h.fixed hx)
    refine hh.small h.cols h.rows he fun j y hy => ?_
    rw [← Finset.sum_filter_add_sum_filter_not _ (special F G ε B A j)]
    have hm := h.cols.exceptions_le h.rows.divided he j ((h.fixed hx).batches j)
    have ht := h.cols.expensive he y (blocked F G φ.symm) hm
    have hu := h.cols.ordinary h.rows he j y (blocked F G φ.symm)
      (h.cols.high (φ := φ) he hy)
    exact (add_le_add ht hu).trans_eq (by ring)
  apply empty_cost
  intro x y hh
  exact hx ⟨_,(φ.symm hh.choose).property⟩

end Papers.Paper01.Table
