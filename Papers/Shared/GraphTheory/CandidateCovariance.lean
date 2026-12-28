module

public import Papers.Shared.GraphTheory.ClusterAllocation
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

/-- Positive covariance with denominators cleared. The diagonal is included. -/
def excess (B S T : Finset W) :=
  max 0 ((B.card:ℝ)*(S ∩ T).card - S.card*(T.card:ℝ))

def potential (B : Finset W) (F : Finset V) (C : V → Finset W) :=
  ∑ x ∈ F, ∑ y ∈ F, excess B (C x) (C y)

def deficit (B S : Finset W) (v : W) :=
  (S.card:ℝ) - B.card*(if v ∈ S then (1:ℝ) else 0)

theorem excess_symm (B S T : Finset W) : excess B S T = excess B T S := by
  unfold excess
  rw [Finset.inter_comm,mul_comm (S.card:ℝ)]

theorem excess_nonneg (B S T : Finset W) : 0 ≤ excess B S T := le_max_left _ _

theorem excess_upper (B : Finset W) (hs : S ⊆ B) (T : Finset W) :
    excess B S T ≤ (B.card:ℝ)^2 := by
  apply max_le (sq_nonneg _)
  rw [sq]
  apply (sub_le_self _ (by positivity)).trans
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left.trans hs))) (by positivity)

theorem deficit_sum (B S A : Finset W) :
    ∑ v ∈ A, deficit B S v = (A.card:ℝ)*S.card - B.card*((S ∩ A).card:ℝ) := by
  unfold deficit
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_comm]

theorem deficit_cross (hs : S ⊆ B) (ht : T ⊆ B) :
    ∑ v ∈ B, deficit B S v * deficit B T v ≤ B.card * excess B S T := by
  have h (v : W) :
      deficit B S v * deficit B T v =
        (S.card:ℝ)*deficit B T v -
        (B.card:ℝ)*(if v ∈ S then deficit B T v else 0) := by
    unfold deficit
    by_cases hv : v ∈ S <;> simp only [hv,↓reduceIte] <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs,deficit_sum,deficit_sum,
    Finset.inter_eq_left.mpr ht,Finset.inter_comm T S]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg (α:=ℝ) B.card))
  ring_nf
  exact le_rfl

theorem potential_mono (h : X ⊆ F) :
    potential B X C ≤ potential B F C := by
  apply (Finset.sum_le_sum (s := X) fun x _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => excess B (C x) (C y))
      h (fun _ _ _ => excess_nonneg _ _ _)).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => excess_nonneg _ _ _)

theorem deficit_square (hc : ∀ x ∈ X, C x ⊆ B) :
    ∑ v ∈ B, (∑ x ∈ X, deficit B (C x) v)^2 ≤ B.card * potential B X C := by
  simp_rw [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm,potential,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy => deficit_cross (hc x hx) (hc y hy)

/-- A discrepancy estimate for every set of rows and every set of
    available positions, even if they are chosen adaptively. -/
theorem candidate_discrepancy (hc : ∀ x ∈ X, C x ⊆ B) (hx : X ⊆ F) (ha : A ⊆ B) :
    (∑ x ∈ X, ((A.card:ℝ)*(C x).card - B.card*((C x ∩ A).card:ℝ)))^2 ≤
      A.card*(B.card * potential B F C) := by
  simp_rw [← deficit_sum]
  rw [Finset.sum_comm]
  apply sq_sum_le_card_mul_sum_sq.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans
    ((deficit_square hc).trans (mul_le_mul_of_nonneg_left (potential_mono hx) (Nat.cast_nonneg _)))

end Papers.Shared.Regular
