module

public import Papers.Paper01.Arrays.Problem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' : ℝ} {d o : ℕ} {A : Problem L}

theorem A1.weight_le (h : A1 L T d o s q) (hq : 0 < q) (p : P) :
    entryWeight L p ≤ q ^ 100 := by
  rw [entryWeight, one_div, inv_le_comm₀ (size_pos L _) (pow_pos hq _)]
  exact (h.1 _).1

theorem A1.card_le_mass (h : A1 L T d o s q) (U : Finset (P × X)) :
    (U.card : ℝ) ≤ entryMass L U * s ^ d := by
  rw [entryMass, Finset.sum_mul]
  calc
    _ = ∑ _i ∈ U, (1:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [entryWeight, one_div, ← div_eq_inv_mul, le_div_iff₀ (size_pos L _), one_mul]
      exact (h.1 _).2

theorem SmallTest.card_le {U : Finset (P × X)} (h : SmallTest L q U)
    (h₁ : A1 L T d o s q) (hs : 0 ≤ s) :
    (U.card : ℝ) ≤ 10 * s ^ d :=
  (h₁.card_le_mass U).trans (mul_le_mul_of_nonneg_right h.2.1 (pow_nonneg hs _))

theorem A4.card_le (h : A4 A q) (h₁ : A1 L T d o s q) (hs : 0 ≤ s) (hu : q ≤ 1)
    {e : P × X} (he : e ∈ entries L) :
    ((A.I e).card : ℝ) ≤ 2 * s ^ d := by
  apply (h₁.card_le_mass _).trans
  exact mul_le_mul_of_nonneg_right ((h e he).1.trans (by linarith)) (pow_nonneg hs _)

theorem A4.smallTest (h : A4 A q) (hu : q ≤ 1) {e : P × X} (he : e ∈ entries L) :
    SmallTest L q (A.I e) := by
  refine ⟨A.valid _, (h e he).1.trans (by linarith),fun l => ?_⟩
  apply le_trans _ ((h e he).2 (lineIndex L l))
  exact mass_mono L (Finset.inter_subset_inter (Finset.Subset.refl _) (line_square L l))

theorem A4.local_count (h : A4 A q) {e : P × X} (he : e ∈ entries L) (j : J) :
    ((A.I e ∩ square L j).card : ℝ) ≤ q ^ 100 * size L j := by
  have ht := (h e he).2 j
  rw [mass_of_subset L (j := j) Finset.inter_subset_right] at ht
  exact (div_le_iff₀ (size_pos L j)).mp ht

/-- The designated matching is a test only, not a candidate placement. -/
def diagonal (L : Layout P X J) (j : J) :=
  (slots L j).image fun p => (p,L.rows p)

theorem mem_diagonal (L : Layout P X J) (e : P × X) (j : J) :
    e ∈ diagonal L j ↔ e.1 ∈ slots L j ∧ L.rows e.1 = e.2 := by
  rcases e with ⟨p,x⟩
  simp [diagonal]

theorem diagonal_subset (L : Layout P X J) (j : J) :
    diagonal L j ⊆ square L j := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_product.mpr ⟨hp, Finset.mem_image_of_mem _ hp⟩

theorem diagonal_mass (L : Layout P X J) (j : J) : entryMass L (diagonal L j) = 1 := by
  rw [mass_of_subset L (diagonal_subset L j), diagonal,
    Finset.card_image_of_injective _ (fun p r h => congrArg Prod.fst h)]
  exact div_self (size_pos L j).ne'

theorem diagonal_line (L : Layout P X J) (j : J) (l : X ⊕ P) :
    diagonal L j ∩ line L l ⊆
      {Sum.elim (fun x => (L.rows.symm x,x)) (fun p => (p,L.rows p)) l} := by
  intro e he
  obtain ⟨hi,hl⟩ := Finset.mem_inter.mp he
  have hm := ((mem_diagonal L _ _).mp hi).2
  rw [Finset.mem_singleton]
  cases l with
  | inl x =>
    have hx := ((mem_row L e x).mp hl).2
    exact Prod.ext (L.rows.injective ((hm.trans hx).trans (L.rows.apply_symm_apply x).symm)) hx
  | inr p =>
    have hp := ((mem_col L e p).mp hl).2
    exact Prod.ext hp (hm.symm.trans (congrArg L.rows hp))

theorem A1.diagonal_test (h : A1 L T d o s q) (hq : 0 < q) (j : J) :
    SmallTest L q (diagonal L j) := by
  refine ⟨(diagonal_subset L j).trans (square_subset L j),
    (diagonal_mass L j).le.trans (by norm_num), fun l => ?_⟩
  apply (mass_mono L (diagonal_line L j l)).trans
  rw [entryMass, Finset.sum_singleton]
  exact h.weight_le hq _

end Papers.Paper01.Arrays
