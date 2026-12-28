module

public import Papers.Paper01.Bijections.TargetCost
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

omit [Fintype J] in
theorem cell_sub (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i : I) (j : J) :
    targets F ε B i (.inl j) ⊆ B.part j :=
  (choices_sub F ε B j (.inl i : I ⊕ W)).trans Finset.sdiff_subset

omit [Fintype J] in
theorem price_batch (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i : I) (y : W) : price F ε B i (.inr y) = 1 := by
  simp [price,targets]

omit [Fintype J] in
theorem price_eq (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i : I) (j : J) (U : Type*) :
    price F ε B i (.inl j) = fee F ε B j (.inl i : I ⊕ U) := by
  by_cases hm : (markedSet F ε B j i).Nonempty <;>
    simp [price,targets,fee,choices,Marked,hm]

omit [Fintype J] in
theorem Lines.price_cell (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hc : C i j) : price F ε B i (.inl j) ≤ 4/(ε*width F) := by
  have hh : Sum.inl i ∈ Slots A (Function.swap C) j :=
    Finset.inl_mem_disjSum.mpr (mem_line.mpr hc)
  rw [price_eq F ε B i j V]
  exact h.fee_le he hh

omit [Fintype J] in
theorem Lines.price_clear (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (i : I) (j : J) (hn : ¬ (markedSet F ε B j i).Nonempty) :
    price F ε B i (.inl j) ≤ 2/width F :=
  (price_eq F ε B i j V).trans_le (h.full_fee (i := j) (p := .inl i) he hn)

/-- F4 restricted to one orientation. -/
structure Rectangles (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (R : V → W → Prop) :
    Prop where
  both : ∀ i, TwoSided R (A.part i) (B.batch i) (Real.sqrt ε * width G)
  mass : ∀ i j, incidence R (A.part i) (B.part j) ≤ ε^10 * width G * width F

omit [Fintype I] in
theorem Rectangles.flip (h : FixedBounds G F ε A B R) :
    Rectangles F G ε B A (Function.swap R) := by
  refine ⟨fun j => ⟨(h.cols j).2,(h.cols j).1⟩,?_⟩
  intro j i
  rw [incidence_swap,mul_right_comm]
  exact h.mass i j

theorem twice_root (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    2/width G * (Real.sqrt ε * width G) = 2 * Real.sqrt ε := by
  have hw := width_pos G
  field_simp

theorem cross_product (h : Room ε T) {D A : ℝ} (hd : 0 < D) (ha : 0 < A) :
    4/(ε*D) * (4/(ε*A) * (ε^10*D*A)) ≤ 16 * Real.sqrt ε := by
  have hp := h.pos
  calc
    _ = 16 * ε^8 := by field_simp; ring
    _ ≤ 16 * Real.sqrt ε :=
      mul_le_mul_of_nonneg_left ((pow_le_of_le_one hp.le h.one (by decide : 8 ≠ 0)).trans
        h.le_sqrt) (by norm_num)

theorem Rectangles.position (hd : Rectangles G F ε A B R)
    (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hp : p ∈ Slots B C i) :
    (∑ x ∈ choices G ε A i p, oldCost G F ε A B R i p x) ≤ 16 * Real.sqrt ε := by
  simp only [oldCost,← Finset.mul_sum]
  have hw := width_pos G
  have hw' := width_pos F
  have he' := he.pos
  cases p with
  | inl j =>
    have hc := mem_line.mp (Finset.inl_mem_disjSum.mp hp)
    have hs := (incidence_mono R ((choices_sub G ε A i (.inl j : J ⊕ W)).trans
      Finset.sdiff_subset) (cell_sub F ε B i j)).trans (hd.mass i j)
    exact (mul_le_mul (h.fee_le he hp) (mul_le_mul (h'.price_cell he hc) hs
      (Finset.sum_nonneg (fun _ _ => hits_nonneg ..)) (by positivity))
      (mul_nonneg (price_nonneg ..) (Finset.sum_nonneg (fun _ _ => hits_nonneg ..)))
        (by positivity)).trans (cross_product he hw hw')
  | inr y =>
    have hy := Finset.inr_mem_disjSum.mp hp
    have hh := (hits_mono (Function.swap R) y
      ((choices_sub G ε A i (.inr y)).trans Finset.sdiff_subset)).trans ((hd.both i).2 y hy)
    simp only [price_batch,one_mul,targets,hits,Finset.sum_singleton]
    refine (mul_le_mul (h.full_fee (p := .inr y) (i := i) he (fun hh => hh)) hh
      (hits_nonneg ..) (by positivity)).trans ?_
    rw [twice_root]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

end Papers.Paper01.Table
