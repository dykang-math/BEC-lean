module

public import Papers.Paper01.Rounds.IsolatedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

theorem union_cost (A B : Finset I) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ A ∪ B, w i ≤ (∑ i ∈ A, w i) + ∑ i ∈ B, w i := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hw i)

theorem excluded_ne {j : I} (hj : j ∈ excluded D S i k) : j ≠ i ∧ j ≠ k := by
  simpa using (Finset.mem_sdiff.mp hj).2

theorem alone_iff (D : Network I) (S : Finset I) (x : I → Bool) (i k : I) :
    alone D S x i k ↔ restricts (insert i (insert k (excluded D S i k)))
      (fun j => decide (j = i ∨ j = k)) x := by
  constructor
  · rintro ⟨hi,hk,hn⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa using hi
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa using hk
    simp [hn j hj,(excluded_ne hj).1,(excluded_ne hj).2]
  intro hx
  exact ⟨by simpa using hx i (Finset.mem_insert_self _ _),
    by simpa using hx k (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    fun j hj => by simpa [(excluded_ne hj).1,(excluded_ne hj).2] using hx j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))⟩

variable [Fintype I]

theorem alone_prob (p : Bias I) (S : Finset I) (hne : k ∉ D.near i) :
    p.avg (fun x => flag (alone D S x i k)) =
      p.prob i * p.prob k * ∏ j ∈ excluded D S i k, (1 - p.prob j) := by
  have hi : i ≠ k := fun he => hne (he ▸ D.self i)
  have ht : i ∉ insert k (excluded D S i k) :=
    fun h => (Finset.mem_insert.mp h).elim hi (fun hh => (excluded_ne hh).1 rfl)
  have hk : k ∉ excluded D S i k := fun h => (excluded_ne h).2 rfl
  simp only [alone_iff]
  rw [p.restricts_prob,Finset.prod_insert ht,Finset.prod_insert hk,mul_assoc]
  simp only [Bias.bit,eq_self,true_or,or_true,decide_true,ite_true]
  congr 1
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [(excluded_ne hj).1,(excluded_ne hj).2]

theorem Round.excluded_cost (h : Round D w p) (hs : ∑ j ∈ S, w j ≤ 1) (i k : I) :
    ∑ j ∈ excluded D S i k, p.prob j ≤ 14*θ := by
  have hw : ∑ j ∈ excluded D S i k, w j ≤ 7 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset
      (s := S ∪ D.near i ∪ D.near k) (t := {i,k})) (fun j _ _ => h.nonneg j))
    linarith only [hs,h.total i,h.total k,union_cost S (D.near i) h.nonneg,
      union_cost (S ∪ D.near i) (D.near k) h.nonneg]
  apply (Finset.sum_le_sum (s := excluded D S i k) (fun j _ => h.rate j)).trans
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hw theta_pos.le]

theorem Round.alone_lower (h : Round D w p) (hs : ∑ j ∈ S, w j ≤ 1)
    (hne : k ∉ D.near i) :
    θ^2/2 * (w i * w k) ≤ p.avg (fun x => flag (alone D S x i k)) := by
  rw [alone_prob p S hne]
  have he : (1:ℝ)/2 ≤ ∏ j ∈ excluded D S i k, (1 - p.prob j) := by
    apply le_trans _ (product_floor _ _ (fun j _ => p.nonneg j) (fun j _ => p.atMost j))
    have hb := h.excluded_cost hs i k
    unfold θ at hb
    linarith only [hb]
  rw [show θ^2/2 * (w i * w k) = θ*w i * (θ*w k) * (1/2) by ring]
  exact mul_le_mul (mul_le_mul (h.rate_lower i) (h.rate_lower k)
    (mul_nonneg theta_pos.le (h.nonneg k)) (p.nonneg i)) he
    (by norm_num) (mul_nonneg (p.nonneg i) (p.nonneg k))

end Papers.Paper01.Rounds
