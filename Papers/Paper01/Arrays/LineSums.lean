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

/-- Slice an arbitrary weighted set in a square by its row or column coordinate. -/
theorem sum_slices {α : Type*} (a : Finset α) (f : P × X → α)
    (U : Finset (P × X)) (w : P × X → ℝ) (j : J) (l : α → Finset (P × X))
    (ha : ∀ i ∈ square L j, f i ∈ a)
    (hl : ∀ x ∈ a, ∀ i, i ∈ l x ↔ i ∈ square L j ∧ f i = x) :
    (∑ x ∈ a, ∑ i ∈ U ∩ l x, w i) = ∑ i ∈ U ∩ square L j, w i := by
  have hm : ∀ i ∈ U ∩ square L j, f i ∈ a := fun i hi => ha i (Finset.mem_inter.mp hi).2
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  ext i
  rw [Finset.mem_inter, hl x hx, Finset.mem_filter, Finset.mem_inter, and_assoc]

theorem sum_rows (L : Layout P X J) (U : Finset (P × X)) (w : P × X → ℝ) (j : J) :
    (∑ x ∈ rowsAt L j, ∑ i ∈ U ∩ row L x, w i) = ∑ i ∈ U ∩ square L j, w i := by
  apply sum_slices (f := Prod.snd)
  · exact fun _ hi => (Finset.mem_product.mp hi).2
  intro x hx i
  rw [mem_row, mem_entries, mem_square]
  have h : rowIndex L x = j := (mem_rows _ _ _).mp hx
  apply and_congr_left
  intro he
  rw [he, h]
  simp [eq_comm]

theorem sum_cols (L : Layout P X J) (U : Finset (P × X)) (w : P × X → ℝ) (j : J) :
    (∑ p ∈ slots L j, ∑ i ∈ U ∩ col L p, w i) = ∑ i ∈ U ∩ square L j, w i := by
  apply sum_slices (f := Prod.fst)
  · exact fun _ hi => (Finset.mem_product.mp hi).1
  intro p hp i
  rw [mem_col, mem_entries, mem_square]
  apply and_congr_left
  intro he
  rw [he, (mem_slots _ _ _).mp hp]
  simp

theorem A3.forbidden_mass {A : Problem L} {s ζ ζ' q : ℝ} (h : A3 A ζ ζ')
    (hg : GraphParameters s ζ ζ' q) (j : J) :
    entryMass L (A.forbidden ∩ square L j) ≤ q/2 * size L j := by
  rw [hg.2.2.2.2.1]
  rcases le_total ζ ζ' with hz|hz
  · rw [min_eq_left hz, entryMass, ← sum_rows]
    apply (Finset.sum_le_sum (fun x (_ : x ∈ rowsAt L j) => h.1 x)).trans_eq
    rw [Finset.sum_const, nsmul_eq_mul, rows_card, mul_comm]
  · rw [min_eq_right hz, entryMass, ← sum_cols]
    apply (Finset.sum_le_sum (fun p (_ : p ∈ slots L j) => h.2 p)).trans_eq
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl

theorem A3.forbidden_count {A : Problem L} {s ζ ζ' q : ℝ} (h : A3 A ζ ζ')
    (hg : GraphParameters s ζ ζ' q) (j : J) :
    ((A.forbidden ∩ square L j).card : ℝ) ≤ q/2 * (size L j : ℝ) ^ 2 := by
  have ht := h.forbidden_mass hg j
  rw [mass_of_subset L (j := j) Finset.inter_subset_right] at ht
  rw [sq, ← mul_assoc]
  exact (div_le_iff₀ (size_pos L j)).mp ht

theorem entryWeight_probability (L : Layout P X J) {p : P} {x : X}
    (h : (p,x) ∈ entries L) :
    ∃ (a b : ↥(slots L (L.slot p))), a.val = p ∧ L.rows b.val = x ∧
    (given Finset.univ).real {σ : ↥(slots L (L.slot p)) ≃ ↥(slots L (L.slot p)) | σ a = b} =
      entryWeight L p := by
  let U := ↥(slots L (L.slot p))
  let a : U := ⟨p,(mem_slots _ _ _).mpr rfl⟩
  let b : U := ⟨L.rows.symm x,(mem_slots _ _ _).mpr ((mem_entries L _).mp h)⟩
  refine ⟨a,b,rfl,L.rows.apply_symm_apply _,?_⟩
  have hh := given_one (S := ∅) (τ := Equiv.refl U) (p := a) (u := b)
    (by simp) (by simp)
  rw [prescription_empty, freeSize, Finset.card_empty, Nat.cast_zero, sub_zero,
    Fintype.card_coe] at hh
  change (given (Finset.univ : Finset (U ≃ U))).real {σ : U ≃ U | σ a = b} =
    1 / ((slots L (L.slot p)).card : ℝ)
  have same (i j : Fintype (U ≃ U)) : @Finset.univ _ i = @Finset.univ _ j :=
    congrArg (@Finset.univ (U ≃ U)) (Subsingleton.elim i j)
  refine Eq.trans ?_ hh
  exact congrArg (fun s : Finset (U ≃ U) => (given s).real {σ | σ a = b}) (same _ _)

end Papers.Paper01.Arrays
