module

public import Papers.Paper01.Arrays.Problem
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}

def Problem.goodCols (A : Problem L) (ζ : ℝ) (j : J) :=
  (slots L j).filter fun p => A.colMax p ≤ 1 - ζ/4

def Problem.goodRows (A : Problem L) (ζ' : ℝ) (j : J) :=
  (rowsAt L j).filter fun x => A.rowMax x ≤ 1 - ζ'/4

theorem goodCol_iff (A : Problem L) (ζ : ℝ) (j : J) (p : P) :
    p ∈ A.goodCols ζ j ↔ p ∈ slots L j ∧ ∀ x ∈ rowsAt L j, ζ/4 ≤ 1 - A.gain (p,x) := by
  rw [Problem.goodCols, Finset.mem_filter]
  apply and_congr_right
  intro hp
  have he := (mem_slots L p j).mp hp
  subst j
  exact ⟨fun h x hx => by
    have ht := (Finset.le_sup' (fun y => A.gain (p,y)) hx).trans h
    linarith, fun h => Finset.sup'_le _ _ fun x hx => by linarith [h x hx]⟩

theorem goodRow_iff (A : Problem L) (ζ' : ℝ) (j : J) (x : X) :
    x ∈ A.goodRows ζ' j ↔ x ∈ rowsAt L j ∧ ∀ p ∈ slots L j, ζ'/4 ≤ 1 - A.gain (p,x) := by
  rw [Problem.goodRows, Finset.mem_filter]
  apply and_congr_right
  intro hx
  have he : rowIndex L x = j := (mem_rows L j x).mp hx
  subst j
  exact ⟨fun h p hp => by
    have ht := (Finset.le_sup' (fun u => A.gain (u,x)) hp).trans h
    linarith, fun h => Finset.sup'_le _ _ fun p hp => by linarith [h p hp]⟩

theorem good_fraction {α : Type*} (S : Finset α) (f : α → ℝ)
    (hn : S.Nonempty) {z : ℝ} (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x)
    (h : (∑ x ∈ S, f x) / S.card ≤ 1 - z/2) :
    z * S.card / 4 ≤ ((S.filter fun x => f x ≤ 1 - z/4).card : ℝ) := by
  have hb := (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))).mp h
  have hp (x : α) : 1 - f x ≤ (if f x ≤ 1 - z/4 then (1:ℝ) else 0) + z/4 := by
    split <;> linarith [hf x]
  have hs := Finset.sum_le_sum (s := S) fun x _ => hp x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
  linarith

theorem A5.good_lines {A : Problem L} {ζ ζ' : ℝ} (h : A5 A ζ ζ')
    (hz : 0 ≤ ζ) (hz' : 0 ≤ ζ') (j : J) :
    ζ * size L j / 4 ≤ ((A.goodCols ζ j).card : ℝ) ∧
    ζ' * size L j / 4 ≤ ((A.goodRows ζ' j).card : ℝ) := by
  constructor
  · apply good_fraction (slots L j) A.colMax (slots_nonempty L _) hz _ (h j).1
    intro p
    obtain ⟨x,hx⟩ := rows_nonempty L (L.slot p)
    exact (A.gain_nonneg (p,x)).trans (Finset.le_sup' (fun y => A.gain (p,y)) hx)
  · rw [← rows_card L j]
    apply good_fraction (rowsAt L j) A.rowMax (rows_nonempty L _) hz'
    · intro x
      obtain ⟨p,hp⟩ := slots_nonempty L (rowIndex L x)
      exact (A.gain_nonneg (p,x)).trans (Finset.le_sup' (fun u => A.gain (u,x)) hp)
    · rw [rows_card]
      exact (h j).2

/-- The average of column maxima controls every fixed row simultaneously. -/
theorem A5.row_gap {A : Problem L} {ζ ζ' : ℝ} (h : A5 A ζ ζ')
    {j : J} {x : X} (hx : x ∈ rowsAt L j) :
    ζ * size L j / 2 ≤ ∑ p ∈ slots L j, (1 - A.gain (p,x)) := by
  have hp (p : P) (hm : p ∈ slots L j) : A.gain (p,x) ≤ A.colMax p := by
    refine Finset.le_sup' (fun y => A.gain (p,y)) (b := x) (s := rowsAt L (L.slot p)) ?_
    rwa [(mem_slots L p j).mp hm]
  have hu := (Finset.sum_le_sum hp).trans ((div_le_iff₀ (size_pos L j)).mp (h j).1)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    show (slots L j).card = size L j from rfl]
  linarith

theorem A5.col_gap {A : Problem L} {ζ ζ' : ℝ} (h : A5 A ζ ζ')
    {j : J} {p : P} (hp : p ∈ slots L j) :
    ζ' * size L j / 2 ≤ ∑ x ∈ rowsAt L j, (1 - A.gain (p,x)) := by
  have hx (x : X) (hm : x ∈ rowsAt L j) : A.gain (p,x) ≤ A.rowMax x := by
    refine Finset.le_sup' (fun u => A.gain (u,x)) (b := p) (s := slots L (rowIndex L x)) ?_
    rwa [show rowIndex L x = j from (mem_rows _ _ _).mp hm]
  have hu := (Finset.sum_le_sum hx).trans ((div_le_iff₀ (size_pos L j)).mp (h j).2)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, rows_card]
  linarith

end Papers.Paper01.Arrays
