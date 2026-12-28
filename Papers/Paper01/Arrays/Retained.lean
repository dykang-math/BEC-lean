module

public import Papers.Paper01.Arrays.GoodLines
public import Papers.Paper01.Arrays.LineSums
public import Papers.Paper01.Arrays.Enlargement

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' : ℝ} {d o : ℕ} {A : Problem L}

def vacant {α : Type*} (B : Finset α) (lines : α → Finset (P × X)) (M : Finset (P × X)) :=
  B.filter fun x => M ∩ lines x = ∅

def freeRows (L : Layout P X J) (M : Finset (P × X)) (j : J) :=
  vacant (rowsAt L j) (row L) M

def freeCols (L : Layout P X J) (M : Finset (P × X)) (j : J) :=
  vacant (slots L j) (col L) M

def uncoveredMass {α : Type*} [Fintype α] (L : Layout P X J) (lines : α → Finset (P × X))
    (M U : Finset (P × X)) :=
  ∑ x ∈ vacant Finset.univ lines M, entryMass L (U ∩ lines x)

def matching (L : Layout P X J) (M : Finset (P × X)) : Prop :=
  ∀ l, (M ∩ line L l).card ≤ 1

def Problem.middle (A : Problem L) (M : Finset (P × X)) (ζ ζ' : ℝ) (j : J) :=
  M ∩ (A.goodCols ζ j ×ˢ A.goodRows ζ' j)

/-- Conditions (ii) and (iii) on a single square. The error for cuts is
additive and may dominate the main term for small rectangles. -/
structure FreeBounds (A : Problem L) (M : Finset (P × X))
    (ζ ζ' q c₁ c C : ℝ) (j : J) : Prop where
  rows : ∀ x ∈ rowsAt L j, c * ζ * size L j ≤ ((A.available M ∩ row L x).card : ℝ)
  cols : ∀ p ∈ slots L j, c * ζ' * size L j ≤ ((A.available M ∩ col L p).card : ℝ)
  middle : c * ζ * ζ' * size L j ≤ ((A.middle M ζ ζ' j).card : ℝ)
  cutCols : ∀ U ⊆ rowsAt L j, ∀ V ⊆ A.goodCols ζ j,
    c₁ * ζ * U.card * V.card - C * q * (size L j : ℝ)^2 ≤
      ((A.available M ∩ (V ×ˢ U)).card : ℝ)
  cutRows : ∀ U ⊆ A.goodRows ζ' j, ∀ V ⊆ slots L j,
    c₁ * ζ' * U.card * V.card - C * q * (size L j : ℝ)^2 ≤
      ((A.available M ∩ (V ×ˢ U)).card : ℝ)

/-- Required output from the random rounds for the supplied test family. -/
structure Retained [Fintype X] (A : Problem L) (T : Finset (Finset (P × X)))
    (s ζ ζ' q c₁ c C : ℝ) (M : Finset (P × X)) : Prop where
  feasible : A.feasible M
  partialMatching : matching L M
  few : ∀ U ∈ T, ((M ∩ U).card : ℝ) ≤ (Real.log s)^2 / 2
  missedRows : ∀ U ∈ T, uncoveredMass L (row L) M U ≤ C * ζ ^ 5
  missedCols : ∀ U ∈ T, uncoveredMass L (col L) M U ≤ C * ζ' ^ 5
  free : ∀ j, FreeBounds A M ζ ζ' q c₁ c C j

omit [Fintype P] in
theorem count_vacant {α : Type*} (B : Finset α) (lines : α → Finset (P × X))
    (M : Finset (P × X)) (h : ∀ x, (M ∩ lines x).card ≤ 1) :
    (vacant B lines M).card + ∑ x ∈ B, (M ∩ lines x).card = B.card := by
  rw [vacant, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ B, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      split
      next he => simp [he]
      next he =>
        have hb := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
        simpa using le_antisymm (h x) hb
    _ = B.card := by simp

theorem matching.card_free {M : Finset (P × X)} (h : matching L M) (j : J) :
    (freeRows L M j).card = (freeCols L M j).card := by
  have hr := count_vacant (rowsAt L j) (row L) M (fun x => h (.inl x))
  have hc := count_vacant (slots L j) (col L) M (fun p => h (.inr p))
  have he := (sum_rows L M (fun _ => 1) j).trans (sum_cols L M (fun _ => 1) j).symm
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at he
  rw [rows_card, Nat.cast_inj.mp he] at hr
  exact Nat.add_right_cancel (hr.trans hc.symm)

theorem matching.pairing {M : Finset (P × X)} (h : matching L M) (j : J) :
    Nonempty (↥(freeRows L M j) ≃ ↥(freeCols L M j)) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h.card_free])⟩

theorem diagonal_line_mass (L : Layout P X J) (l : X ⊕ P) :
    entryMass L (diagonal L (lineIndex L l) ∩ line L l) = 1 / size L (lineIndex L l) := by
  rw [mass_of_subset L (Finset.inter_subset_left.trans (diagonal_subset _ _))]
  have hn : (diagonal L (lineIndex L l) ∩ line L l).Nonempty := by
    cases l with
    | inl x =>
      have hd : (L.rows.symm x,x) ∈ diagonal L (rowIndex L x) := by
        rw [mem_diagonal, mem_slots]
        exact ⟨rfl,L.rows.apply_symm_apply _⟩
      refine ⟨_, Finset.mem_inter.mpr ⟨hd,?_⟩⟩
      exact (mem_row L _ x).mpr ⟨square_subset L _ (diagonal_subset _ _ hd),rfl⟩
    | inr p =>
      have hd : (p,L.rows p) ∈ diagonal L (L.slot p) := by
        rw [mem_diagonal, mem_slots]
        exact ⟨rfl,rfl⟩
      refine ⟨_, Finset.mem_inter.mpr ⟨hd,?_⟩⟩
      exact (mem_col L _ p).mpr ⟨square_subset L _ (diagonal_subset _ _ hd),rfl⟩
  have hu := Finset.card_le_card (diagonal_line L (lineIndex L l) l)
  rw [Finset.card_singleton] at hu
  rw [le_antisymm hu (Finset.card_pos.mpr hn), Nat.cast_one]

theorem vacant_bound {α : Type*} [Fintype α] {B : Finset α}
    {lines : α → Finset (P × X)} {M U : Finset (P × X)} {j : J} {z : ℝ}
    (h : uncoveredMass L lines M U ≤ z)
    (he : ∀ x ∈ B, entryMass L (U ∩ lines x) = 1 / size L j) :
    ((vacant B lines M).card : ℝ) ≤ z * size L j := by
  have hsub : vacant B lines M ⊆ vacant Finset.univ lines M :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have ht := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => entryMass L (U ∩ lines x))
    hsub (fun _ _ _ => mass_nonneg L _)).trans h
  rw [Finset.sum_congr (rfl : vacant B lines M = _) (g := fun _ => 1 / (size L j : ℝ))
    (fun x hx => he x (Finset.mem_filter.mp hx).1), Finset.sum_const, nsmul_eq_mul,
    ← mul_div_assoc, mul_one] at ht
  exact (div_le_iff₀ (size_pos L j)).mp ht

theorem Retained.free_le [Fintype X] [Fintype J] {c₁ c C : ℝ} {M : Finset (P × X)}
    (h : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (j : J) :
    ((freeRows L M j).card : ℝ) ≤ C * q * size L j ∧
    ((freeCols L M j).card : ℝ) ≤ C * q * size L j := by
  rw [← h.partialMatching.card_free, and_self, hg.2.2.2.2.1]
  have ht := diagonal_mem A T j
  rcases le_total ζ ζ' with hz|hz
  · rw [min_eq_left hz]
    apply vacant_bound (h.missedRows _ ht)
    intro x hx
    have hj : lineIndex L (.inl x) = j := (mem_rows _ _ _).mp hx
    rw [← hj]
    exact diagonal_line_mass L (.inl x)
  · rw [min_eq_right hz, h.partialMatching.card_free]
    apply vacant_bound (h.missedCols _ ht)
    intro p hp
    have hj : lineIndex L (.inr p) = j := (mem_slots _ _ _).mp hp
    rw [← hj]
    exact diagonal_line_mass L (.inr p)

end Papers.Paper01.Arrays
