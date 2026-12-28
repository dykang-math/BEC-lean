module

public import Papers.Paper01.Arrays.TestSize
public import Papers.Paper01.BlockConstruction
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

variable [Fintype J]

/-- Enlarge the test family and drop empty tests, keeping no duplicates. -/
def enlarged (A : Problem L) (T : Finset (Finset (P × X))) :=
  (T ∪ (entries L).image A.I ∪ Finset.univ.image (diagonal L)).filter Finset.Nonempty

theorem mem_enlarged (A : Problem L) (T : Finset (Finset (P × X))) (U : Finset (P × X)) :
    U ∈ enlarged A T ↔ U.Nonempty ∧
      (U ∈ T ∨ (∃ e ∈ entries L, A.I e = U) ∨ ∃ j, diagonal L j = U) := by
  simp only [enlarged, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, or_assoc, and_comm]

theorem diagonal_mem (A : Problem L) (T : Finset (Finset (P × X))) (j : J) :
    diagonal L j ∈ enlarged A T :=
  (mem_enlarged A T _).mpr ⟨(slots_nonempty L j).image _, .inr (.inr ⟨j,rfl⟩)⟩

theorem incompatible_mem {e : P × X} (h : (A.I e).Nonempty) :
    A.I e ∈ enlarged A T := by
  obtain ⟨i,hi⟩ := h
  exact (mem_enlarged A T _).mpr ⟨⟨i,hi⟩,.inr (.inl ⟨e,A.valid i (A.symm hi),rfl⟩)⟩

theorem enlarged_subset (A : Problem L) (T : Finset (Finset (P × X))) (e : P × X) :
    occurrences (enlarged A T) e ⊆
      occurrences T e ∪ (A.I e).image A.I ∪ {diagonal L (L.slot e.1)} := by
  intro U hU
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp hU
  rcases ((mem_enlarged A T U).mp ht).2 with h|⟨i,_,rfl⟩|⟨j,rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,he⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (A.symm he)))
  · have hj := (mem_slots L e.1 j).mp ((mem_diagonal L e j).mp he).1
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (congrArg _ hj.symm))

theorem enlarged_count (A : Problem L) (T : Finset (Finset (P × X))) (e : P × X) :
    ((occurrences (enlarged A T) e).card : ℝ) ≤
      (occurrences T e).card + ((A.I e).card : ℝ) + 1 := by
  have ht := (Finset.card_le_card (enlarged_subset A T e)).trans
    (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at ht
  exact_mod_cast ht.trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)) _)

omit [Fintype J] in
/-- Local polynomial envelopes can be enlarged before choosing the threshold. -/
theorem enlarged_power (hs : 2 ≤ s) (d o : ℕ) :
    s ^ o + 2 * s ^ d + 1 ≤ s ^ (d + o + 2) := by
  have h₁ : 1 ≤ s := by linarith
  have ho := pow_le_pow_right₀ h₁ (Nat.le_add_left o d)
  have hd := pow_le_pow_right₀ h₁ (Nat.le_add_right d o)
  rw [pow_add s (d+o)]
  apply le_trans (b := s ^ (d + o) * 4)
  · linarith [one_le_pow₀ h₁ (n := d+o)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg (by linarith) _)

theorem Hypotheses.enlarge (h : Hypotheses A T d o s ζ ζ' q) (hs : Real.exp 2 ≤ s) :
    Hypotheses A (enlarged A T) d (d + o + 2) s ζ ζ' q := by
  have hs₂ : 2 ≤ s := le_trans (by linarith [Real.add_one_le_exp 2]) hs
  have hs₀ : 0 ≤ s := by linarith
  obtain ⟨hq,hu,_⟩ := graph_scale h.parameters hs
  have hq₁ : q ≤ 1 := by linarith
  refine ⟨h.parameters,⟨h.a1.1,?_⟩,?_,h.a3,h.a4,h.a5⟩
  · intro e he
    exact (enlarged_count A T e).trans
      ((add_le_add_left (add_le_add (h.a1.2 e he) (h.a4.card_le h.a1 hs₀ hq₁ he)) 1).trans
        (enlarged_power hs₂ d o))
  · intro U hu'
    rcases ((mem_enlarged A T U).mp hu').2 with hU|⟨e,he,rfl⟩|⟨j,rfl⟩
    · exact h.a2 U hU
    · exact h.a4.smallTest hq₁ he
    · exact h.a1.diagonal_test hq j

def touching (L : Layout P X J) (T : Finset (Finset (P × X))) (j : J) :=
  T.filter fun U => (U ∩ square L j).Nonempty

omit [Fintype J] in
theorem A1.touching_le (h : A1 L T d o s q) (hs : 0 ≤ s) (j : J) :
    ((touching L T j).card : ℝ) ≤ s ^ (d * 2 + o) := by
  have ht : touching L T j ⊆ (square L j).biUnion (occurrences T) := by
    intro U hU
    obtain ⟨hu,e,he⟩ := Finset.mem_filter.mp hU
    obtain ⟨he',he''⟩ := Finset.mem_inter.mp he
    exact Finset.mem_biUnion.mpr ⟨e,he'',Finset.mem_filter.mpr ⟨hu,he'⟩⟩
  apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card ht).trans Finset.card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun i hi => h.2 i (square_subset L j hi)))
  rw [Finset.sum_const, nsmul_eq_mul, square_card, Nat.cast_pow, pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.1 j).2 2)
    (pow_nonneg hs _)

end Papers.Paper01.Arrays
