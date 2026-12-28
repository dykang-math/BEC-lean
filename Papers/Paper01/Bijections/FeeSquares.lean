module

public import Papers.Paper01.Bijections.TwoRows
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


/-- Majorize both the square of a cell's fee and the square of an
unrestricted fee. Only marked columns need the larger estimate. -/
def cellBudget (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (i : I) (j : J) :=
  (2/width G)^2 +
    if (markedSet G ε A i j).Nonempty then (4/(ε*width G))^2 else 0

omit [Fintype I] [Fintype J] in
theorem budget_min (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (i) (j) : (2/width G)^2 ≤ cellBudget G ε A i j :=
  le_add_of_nonneg_right (ite_nonneg (sq_nonneg _) le_rfl)

omit [Fintype I] in
theorem Lines.budget_sq (h : Lines G F ε T A B C) (he : Room ε T)
    (hp : Sum.inl j ∈ Slots B C i) :
    fee G ε A i (.inl j : J ⊕ W)^2 ≤ cellBudget G ε A i j := by
  by_cases hm : (markedSet G ε A i j).Nonempty
  · rw [cellBudget,ite_eq_left hm]
    exact (pow_le_pow_left₀ (fee_nonneg ..) (h.fee_le he hp) _).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  exact (pow_le_pow_left₀ (fee_nonneg ..) (h.full_fee (i := i) (p := .inl j) he hm) _).trans (budget_min ..)

omit [Fintype I] in
theorem Lines.budgets (h : Lines G F ε T A B C) (he : Room ε T) (i : I) :
    ∑ j ∈ line C i, cellBudget G ε A i j ≤ 24/width G := by
  have hw := width_pos G
  have he' := he.pos
  have hc := h.positions he i
  rw [Slots,Finset.card_disjSum,Nat.cast_add] at hc
  have hl : ((line C i).card : ℝ) ≤ 2*width G :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hc
  unfold cellBudget
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (h.marks he i) (sq_nonneg _))).trans
  rw [show ε^45 * width G * (4/(ε*width G))^2 = 16*ε^43/width G by field_simp; ring]
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_one₀ he'.le he.one (n := 43)) (by norm_num)) hw.le)).trans_eq
  field_simp
  ring

def cellShare (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (k : I) (t : J ⊕ W) :=
  match p with
  | .inl j => cellBudget G ε A i j * opposite F ε B i (.inl j) k t
  | .inr _ => 0

def fixedShare (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (i : I) (p : J ⊕ W) (k : I) (t : J ⊕ W) :=
  match p,t with
  | .inr u,.inr v => (2/width G)^2 * opposite F ε B i (.inr u) k (.inr v)
  | .inl _,_ => 0
  | .inr _,.inl _ => 0

theorem Lines.two_fees (h : Lines G F ε T A B C) (he : Room ε T)
    (hp : p ∈ Slots B C i) (ht : t ∈ Slots B C k) :
    toll G F ε A B i p k t ≤ cellShare G F ε A B i p k t +
      cellShare G F ε A B k t i p + fixedShare G F ε B i p k t := by
  have hf (l : I) (w : W) : fee G ε A l (.inr w : J ⊕ W)^2 ≤ (2/width G)^2 :=
    pow_le_pow_left₀ (fee_nonneg ..) (h.full_fee (i := l) (p := .inr w) he (fun hh => hh)) _
  have hs := sq_nonneg (fee G ε A i p - fee G ε A k t)
  rw [toll,← mul_assoc]
  rcases p with j|u <;> rcases t with l|v
  · rw [cellShare,cellShare,fixedShare,add_zero,opposite_symm F ε B k,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (opposite_nonneg ..)
    linarith only [hs,h.budget_sq he hp,h.budget_sq he ht,sq_nonneg (fee G ε A i (.inl j : J ⊕ W)),
      sq_nonneg (fee G ε A k (.inl l : J ⊕ W))]
  · rw [cellShare,cellShare,fixedShare,add_zero,add_zero]
    apply mul_le_mul_of_nonneg_right _ (opposite_nonneg ..)
    linarith only [hs,h.budget_sq he hp,(hf k v).trans (budget_min G ε A i j)]
  · rw [cellShare,cellShare,fixedShare,zero_add,add_zero,opposite_symm F ε B k]
    apply mul_le_mul_of_nonneg_right _ (opposite_nonneg ..)
    linarith only [hs,h.budget_sq he ht,(hf i u).trans (budget_min G ε A k l)]
  rw [cellShare,cellShare,fixedShare,zero_add,zero_add]
  apply mul_le_mul_of_nonneg_right _ (opposite_nonneg ..)
  linarith only [hs,hf i u,hf k v]

end Papers.Paper01.Table
