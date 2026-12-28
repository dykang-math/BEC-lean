module

public import Papers.Shared.GraphTheory.ReducedSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

open Finpartition
variable {W I : Type}
  {G : SimpleGraph W} [DecidableRel G.Adj] {U : I → Finset W}
  {A B S T : Finset W} {n k m c K L : ℕ} {ε η α p : ℝ}

/-- Signed row discrepancy for a single test set. -/
def discrepancy (G : SimpleGraph W) [DecidableRel G.Adj] (a : ℝ) (T : Finset W) (x : W) :=
  (hitsIn G x T:ℝ) - a*T.card

theorem discrepancy_sum (G : SimpleGraph W) [DecidableRel G.Adj] (a : ℝ) (S T : Finset W) :
    ∑ x ∈ S, discrepancy G a T x = (density G S T-a)*S.card*T.card := by
  simp only [discrepancy,Finset.sum_sub_distrib,hits_sum,Finset.sum_const,nsmul_eq_mul]
  ring

/-- Cut-norm bound for every pair of subfamilies, including small ones. -/
theorem uniform_cut (h : G.IsUniform ε A B) (hs : S ⊆ A) (ht : T ⊆ B) :
    |∑ x ∈ S, discrepancy G (density G A B) T x| ≤ ε*A.card*B.card := by
  rw [discrepancy_sum,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S.card),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) T.card)]
  have hs' : (S.card:ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card hs)
  have ht' : (T.card:ℝ) ≤ B.card := Nat.cast_le.mpr (Finset.card_le_card ht)
  have hε := h.pos
  have hu : |density G S T - density G A B| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := density_unit G S T
    obtain ⟨h₃,h₄⟩ := density_unit G A B
    rw [abs_le]
    constructor <;> linarith
  rcases le_total (A.card*ε) (S.card:ℝ) with h₁|h₁
  · rcases le_total (B.card*ε) (T.card:ℝ) with h₂|h₂
    · have h₃ : |density G S T - density G A B| ≤ ε := (h hs ht h₁ h₂).le
      gcongr
    calc
      _ ≤ 1*(A.card:ℝ)*(B.card*ε) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 1*(A.card*ε)*(B.card:ℝ) := by gcongr
    _ = _ := by ring

/-- Total absolute error from the pair density across the whole first
    part. The test set in the second part may be arbitrarily small. -/
theorem uniform_rows (h : G.IsUniform ε A B) (ht : T ⊆ B) :
    ∑ x ∈ A, |discrepancy G (density G A B) T x| ≤ 2*ε*A.card*B.card := by
  let f := discrepancy G (density G A B) T
  let S := A.filter fun x => 0 ≤ f x
  have hs : S ⊆ A := Finset.filter_subset _ _
  have hp := (abs_le.mp (uniform_cut h hs ht)).2
  have hn := (abs_le.mp (uniform_cut h (show A \ S ⊆ A from Finset.sdiff_subset) ht)).1
  have e₁ : ∑ x ∈ S, |f x| = ∑ x ∈ S, f x :=
    Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2
  have e₂ : ∑ x ∈ A \ S, |f x| = -(∑ x ∈ A \ S, f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => abs_of_nonpos (le_of_not_ge ?_)
    exact fun hu => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,hu⟩)
  change ∑ x ∈ A, |f x| ≤ _
  rw [← Finset.sum_sdiff hs,e₁,e₂]
  unfold f
  linarith only [hp,hn]

end Papers.Shared.Regular
