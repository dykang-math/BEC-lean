module

public import Papers.Shared.GraphTheory.AvailableRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

def raised (B : Finset W) (C D : V → Finset W) (y z : V) :=
  max 0 (excess B (D y) (D z) - excess B (C y) (C z))

theorem raised_upper (hc : D y ⊆ B) : raised B C D y z ≤ (B.card:ℝ)^2 :=
  max_le (sq_nonneg _) ((sub_le_self _ (excess_nonneg _ _ _)).trans (excess_upper B hc _))

/-- Charge changes to the rows that actually move, allowing for both
    orientations of each affected ordered pair. -/
theorem potential_growth (h : ∀ y ∈ F, y ∉ X → D y = C y)
    (hs : ∀ y ∈ F ∩ X, ∑ z ∈ F, raised B C D y z ≤ a) :
    potential B F D ≤ potential B F C + 2*((F ∩ X).card:ℝ)*a := by
  let t (y z) := if y ∈ X then raised B C D y z else 0
  have hn (y z) : 0 ≤ t y z := by
    unfold t
    split
    · exact le_max_left _ _
    exact le_rfl
  have hx (y z : V) (hy : y ∈ X) :
      excess B (D y) (D z) ≤ excess B (C y) (C z) + t y z := by
    unfold t
    rw [ite_eq_left hy,add_comm,← sub_le_iff_le_add]
    exact le_max_right _ _
  have hh (y) (hy : y ∈ F) (z) (hz : z ∈ F) :
      excess B (D y) (D z) ≤ excess B (C y) (C z) + t y z + t z y := by
    by_cases u : y ∈ X
    · exact (hx y z u).trans (le_add_of_nonneg_right (hn _ _))
    by_cases v : z ∈ X
    · rw [excess_symm B (D y),excess_symm B (C y)]
      exact (hx z y v).trans (add_le_add_left (le_add_of_nonneg_right (hn _ _)) _)
    rw [h y hy u,h z hz v]
    exact (le_add_of_nonneg_right (hn y z)).trans (le_add_of_nonneg_right (hn z y))
  have ht : ∑ y ∈ F, ∑ z ∈ F, t y z ≤ ((F ∩ X).card:ℝ)*a := by
    simp only [t,← Finset.ite_sum_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter]
    exact (Finset.sum_le_sum hs).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  have hu := Finset.sum_le_sum (s := F) fun y hy => Finset.sum_le_sum (hh y hy)
  simp only [Finset.sum_add_distrib] at hu
  rw [Finset.sum_comm (f := fun y z => t z y)] at hu
  unfold potential
  linarith only [hu,ht]

end Papers.Shared.Regular
