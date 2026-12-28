module

public import Papers.Paper01.Arrays.CutBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}
  {p : Bias (P × X)} {u : P × X → ℝ} {r : ℕ}

attribute [local instance] entryOrder

variable {j : J} {b : ℝ}

def center (A : Problem L) (ζ ζ' : ℝ) (j : J) :=
  A.goodCols ζ j ×ˢ A.goodRows ζ' j

theorem center_subset_square (A : Problem L) (ζ ζ' : ℝ) (j : J) :
    center A ζ ζ' j ⊆ square L j :=
  Finset.product_subset_product (Finset.filter_subset ..) (Finset.filter_subset ..)

theorem Maintained.square_weight (h : Maintained A T q w) (hq : 0 ≤ q) (j : J) :
    ∑ i ∈ square L j, w i ≤ size L j := by
  have he := sum_cols L (square L j) w j
  rw [Finset.inter_self] at he
  rw [← he]
  apply le_trans (b := ∑ _ ∈ slots L j, (1:ℝ))
  · apply Finset.sum_le_sum
    intro p _
    exact (h.sub Finset.inter_subset_right).trans
      ((h.lines (.inr p)).trans (sub_le_self _ hq))
  simp [size]

theorem A1.reciprocal (h₁ : A1 L T d o s q) (hq : 0 < q) (j : J) :
    1/(size L j : ℝ) ≤ q^100 := by
  obtain ⟨p,hp⟩ := slots_nonempty L j
  simpa only [entryWeight,(mem_slots L p j).mp hp] using h₁.weight_le hq p

variable [Fintype X]

theorem Maintained.middle_estimate (h : Maintained A T q w) (h₁ : A1 L T d o s q)
    (hq : 0 < q) (hu : q ≤ 1) (p : Bias (P × X)) (ζ ζ' : ℝ) (j : J) :
    Estimate A w p (square L j) q 1
      (countStat A.net (center A ζ ζ' j) (1 / size L j)) := by
  refine ⟨countStat_controlled _ _ (one_div_pos.mpr (size_pos L j)).le
    ((h₁.reciprocal hq j).trans (pow_le_pow_of_le_one hq.le hu (by decide))) ?_,
    countStat_scoped _ _ (center_subset_square A ζ ζ' j)⟩
  have hc := (h.sub (center_subset_square A ζ ζ' j)).trans (h.square_weight hq.le j)
  apply (mul_le_mul_of_nonneg_left hc (one_div_pos.mpr (size_pos L j)).le).trans
  rw [one_div,inv_mul_cancel₀ (size_pos L j).ne']
  norm_num

theorem Maintained.line_margin (h : Maintained A T q w) (h₄ : A4 A q)
    (hq : 0 < q) (hu : q ≤ 1) (p : Bias (P × X)) (u : P × X → ℝ) (r : ℕ) (l : X ⊕ P) :
    Estimate A w p (line L l) q 1 (fun x =>
      reserveStat A (line L l) (lineIndex L l) 1 (after A.net u w p r x)) :=
  h.cut_estimate h₄ hq hu one_pos (line_square L l) (by rw [line_card,one_mul])
    (Finset.Subset.refl _) p u r

theorem Maintained.rectangle (h : Maintained A T q w) (h₄ : A4 A q)
    (hq : 0 < q) (hu : q ≤ 1) (p : Bias (P × X)) (u : P × X → ℝ) (r : ℕ)
    (hs : S ⊆ square L j) :
    Estimate A w p (square L j) q (size L j)
      (fun x => reserveStat A S j (size L j) (after A.net u w p r x)) := by
  have hc : (S.card : ℝ) ≤ (size L j : ℝ)*(size L j) := by
    rw [← pow_two,← Nat.cast_pow,← square_card]
    exact Nat.cast_le.mpr (Finset.card_le_card hs)
  exact h.cut_estimate h₄ hq hu (size_pos L j) hs hc hs p u r

end Papers.Paper01.Arrays
