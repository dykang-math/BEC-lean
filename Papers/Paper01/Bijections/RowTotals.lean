module

public import Papers.Paper01.Bijections.FeeSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}


theorem Lines.cell_total (h : Lines G F ε T A B C) (he : Room ε T) (ha : 0 ≤ α)
    (hs : ∀ j, C i j → ∑ t ∈ Slots B C k, opposite F ε B i (.inl j) k t ≤ α) :
    ∑ p ∈ Slots B C i, ∑ t ∈ Slots B C k, cellShare G F ε A B i p k t ≤ 24/width G * α := by
  rw [Slots,Finset.sum_disjSum]
  simp only [cellShare,Finset.sum_const_zero,add_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.budgets he i) ha)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs j (mem_line.mp hj))
    ((sq_nonneg _).trans (budget_min ..))

theorem fixed_total (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) [DecidableRel F.Adj]
    (ε : ℝ) (B : Side W J I) (C : I → J → Prop) (i k) :
    (∑ p ∈ Slots B C i, ∑ t ∈ Slots B C k, fixedShare G F ε B i p k t) =
    (2/width G)^2 * ∑ u ∈ B.batch i, ∑ v ∈ B.batch k, opposite F ε B i (.inr u) k (.inr v) := by
  simp only [Slots,Finset.sum_disjSum,fixedShare,Finset.sum_const_zero,zero_add,Finset.mul_sum]

theorem Lines.toll_total (h : Lines G F ε T A B C) (he : Room ε T) (ha : 0 ≤ α)
    (hs : ∀ j, C i j → ∑ t ∈ Slots B C k, opposite F ε B i (.inl j) k t ≤ α)
    (hs' : ∀ l, C k l → ∑ p ∈ Slots B C i, opposite F ε B k (.inl l) i p ≤ α) :
    (∑ p ∈ Slots B C i, ∑ t ∈ Slots B C k, toll G F ε A B i p k t) ≤
    24/width G * α + 24/width G * α +
    (2/width G)^2 * ∑ u ∈ B.batch i, ∑ v ∈ B.batch k, opposite F ε B i (.inr u) k (.inr v) := by
  apply (Finset.sum_le_sum (s := Slots B C i) fun p hp =>
    Finset.sum_le_sum (s := Slots B C k) fun t ht => h.two_fees he hp ht).trans
  simp only [Finset.sum_add_distrib]
  rw [fixed_total]
  refine add_le_add ?_ le_rfl
  refine add_le_add (h.cell_total he ha hs) ?_
  rw [Finset.sum_comm]
  exact h.cell_total he ha hs'

theorem Lines.toll_self (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (i : I) :
    (∑ p ∈ Slots B C i, ∑ t ∈ Slots B C i, toll G F ε A B i p i t) ≤
    768*ε^58 / width G := by
  have hh (j) (hj : C i j) := h'.same_row he (Finset.inl_mem_disjSum.mpr
    (mem_line.mpr hj) : Sum.inl j ∈ Slots B C i)
  have h0 := he.pos
  apply (h.toll_total he (by positivity : 0 ≤ 16*ε^58) hh hh).trans_eq
  simp only [same_fixed,Finset.sum_const_zero]
  ring

theorem Lines.toll_other (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hn : i ≠ k) (ht : Touch G (A.part i) (A.part k)) :
    (∑ p ∈ Slots B C i, ∑ t ∈ Slots B C k, toll G F ε A B i p k t) ≤
    256*T / width G := by
  have hw := width_pos G
  have hb := h.positions he i
  rw [Slots,Finset.card_disjSum,Nat.cast_add] at hb
  have hc : ((B.batch i).card : ℝ) ≤ 2*width G :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hb
  have ht' := Finset.sum_le_sum (s := B.batch i) fun u hu => h.fixed_ends hu hn ht
  rw [Finset.sum_const,nsmul_eq_mul] at ht'
  have ht0 : 0 ≤ T := le_trans zero_le_one he.test
  apply (h.toll_total he (by norm_num : (0:ℝ) ≤ 5)
    (fun _ hh => h'.cell_to_row he hh k) (fun _ hh => h'.cell_to_row he hh i)).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht'.trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) (sq_nonneg _))).trans
  field_simp
  linarith only [he.test]

end Papers.Paper01.Table
