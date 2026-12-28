module

public import Papers.Paper01.Bijections.MarkedCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

theorem Divided.old_cells (hd : Divided B) {S : Finset J} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : V) (R : V → W → Prop)
    (hl : ∀ j ∈ S, fee G ε A i (.inl j : J ⊕ W) ≤ a)
    (hr : ∀ j ∈ S, price F ε B i (.inl j) ≤ b) :
    (∑ j ∈ S, oldCost G F ε A B R i (.inl j) x) ≤
      a * (b * hits R x (Finset.univ.biUnion B.part)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hits_union hd R x S) hb) ha)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact mul_le_mul (hl j hj) (mul_le_mul (hr j hj) (hits_mono R x (cell_sub F ε B i j))
    (hits_nonneg ..) hb) (mul_nonneg (price_nonneg ..) (hits_nonneg ..)) ha

theorem Lines.expensive (h : Lines G F ε T A B C) (he : Room ε T)
    (x : V) (R : V → W → Prop)
    (hc : ((exceptions G F ε A B C i).card:ℝ) ≤ 2*ε^15*width G) :
    (∑ j ∈ exceptions G F ε A B C i, oldCost G F ε A B R i (.inl j) x) ≤
      8 * Real.sqrt ε := by
  have he' := he.pos
  have hw := width_pos G
  have hh (j) (hj : j ∈ exceptions G F ε A B C i) :
      oldCost G F ε A B R i (.inl j) x ≤ 4/(ε*width G) := by
    have hp : Sum.inl j ∈ Slots B C i :=
      Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp hj).1
    exact (mul_le_of_le_one_right (fee_nonneg ..) (price_bound F ε B i (.inl j) R x)).trans
      (h.fee_le he hp)
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4/(ε*width G))).trans
  calc
    _ = 8 * ε^14 := by field_simp; ring
    _ ≤ 8 * Real.sqrt ε := mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one he'.le he.one (by decide : 14 ≠ 0)).trans he.le_sqrt) (by norm_num)

theorem Lines.ordinary (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (i : I) (x : V) (R : V → W → Prop)
    (hu : hits R x (Finset.univ.biUnion B.part) ≤ 4*ε*width G*width F) :
    (∑ j ∈ (line C i).filter (fun j => ¬ special G F ε A B i j),
      oldCost G F ε A B R i (.inl j) x) ≤ 16 * Real.sqrt ε := by
  have hw := width_pos G
  have hw' := width_pos F
  apply (h'.divided.old_cells (i := i) (S := (line C i).filter
      (fun j => ¬ special G F ε A B i j)) (by positivity : 0 ≤ 2/width G)
    (by positivity : 0 ≤ 2/width F) x R (fun j hj => h.full_fee he
      (fun ht => (Finset.mem_filter.mp hj).2 (.inl ht)))
    (fun j hj => h'.price_clear he i j (fun ht => (Finset.mem_filter.mp hj).2 (.inr ht)))).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 2/width F)) (by positivity : 0 ≤ 2/width G)).trans
  rw [show 2/width G*(2/width F*(4*ε*width G*width F)) = 16*ε by field_simp; ring]
  exact mul_le_mul_of_nonneg_left he.le_sqrt (by norm_num)

theorem Rectangles.batch (hd : Rectangles G F ε A B R)
    (h : Lines G F ε T A B C) (he : Room ε T) (hx : x ∈ A.values i) :
    (∑ y ∈ B.batch i, oldCost G F ε A B R i (.inr y) x) ≤ 2 * Real.sqrt ε := by
  have hh := (hd.both i).1 x (mem_values.mp hx).1
  have hw := width_pos G
  rw [← twice_root G]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/width G))
  rw [hits,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [oldCost,price_batch,one_mul,targets,hits,Finset.sum_singleton]
  exact mul_le_mul_of_nonneg_right (h.full_fee he (fun hn => hn)) (flag_nonneg _)

end Papers.Paper01.Table
