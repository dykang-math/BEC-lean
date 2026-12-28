module

public import Papers.Paper01.Arrays.SwitchMass
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}
  {u v : Switch P X} {D : Menu P X}

variable {U : Finset (P × X)}
variable {F : ↥H → Menu P X}

/-- One menu for each matched vacancy, all relative to the same retained set. -/
structure Batch (A : Problem L) (M : Finset (P × X)) {H : Finset (P × X)}
    (F : ↥H → Menu P X) (t ζ ζ' : ℝ) : Prop where
  fills : Fills L M H
  built : ∀ i, Built (F i) A M (L.slot i.val.1) i.val t ζ ζ'
  stock : ∀ i, Stock (F i) A i.val

def options (A : Problem L) {H : Finset (P × X)} (F : ↥H → Menu P X) (i : ↥H) :=
  (F i).clean A i.val

variable [Fintype X] [Fintype J]

theorem Retained.batch (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (h : Hypotheses A T d o s ζ ζ' q) (hs : SwitchScale c₁ c C t ζ ζ')
    (hp : 18 * max ζ ζ' ≤ t^3) :
    ∃ (H : Finset (P × X)) (F : ↥H → Menu P X), Batch A M F t ζ ζ' := by
  obtain ⟨H,hH⟩ := hr.partialMatching.exists_fills
  have he : ∀ i : ↥H, ∃ D, Built D A M (L.slot i.val.1) i.val t ζ ζ' :=
    fun i => hr.menu h.parameters hs (entry_square L (hH.valid i.property))
  choose F hb using he
  exact ⟨H,F,hH,hb,fun i => (hb i).stock hr.partialMatching
    ((feasible_iff _ _).mp hr.feasible).1 h hs.pos (max_le hs.left_le hs.right_le) hp⟩

theorem Batch.sum_hits (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M) (hg : GraphParameters s ζ ζ' q)
    (ht : 0 < t) (hu : U ∈ enlarged A T) (he : U ⊆ entries L) :
    (∑ i, freq (options A F i) (fun u => (U ∩ added i.val u).Nonempty)) ≤
      2 / (t * ζ^2) * (C * ζ^5) + 2 / (t * ζ'^2) * (C * ζ'^5) +
      4 / (t * min ζ ζ' ^ 2)^2 * (C * q * entryMass L U) := by
  have hz := hg.1
  have hw := hg.2.2.1
  have hm := lt_min hz hw
  have hv := ((feasible_iff _ _).mp hr.feasible).1
  have hh := fun i : ↥H =>
    (h.built i).hit_rate (h.stock i) hr.partialMatching hv ht hz hw U
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (hr.missedRows U hu)
    exact vacancy_sum (row L) Prod.snd h.fills.snd (fun _ hi => (h.fills.vacant _ hi).1)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (hr.missedCols U hu)
    exact vacancy_sum (col L) Prod.fst h.fills.fst (fun _ hi => (h.fills.vacant _ hi).2)
  exact mul_le_mul_of_nonneg_left (h.fills.inner_sum hr hg he) (by positivity)

theorem Batch.sum_removal (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M) (hg : GraphParameters s ζ ζ' q)
    (ht : 0 < t) (a : P × X) :
    (∑ i, freq (options A F i) (fun u => a ∈ removed u)) ≤
      C * q * (6 / (t * min ζ ζ' ^ 2)) := by
  let w : J → ℝ := fun j => if L.slot a.1 = j then 6 / (t * min ζ ζ' ^ 2) else 0
  have hm := lt_min hg.1 hg.2.2.1
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    unfold w
    split <;> positivity
  have hh := h.fills.sum_rate w hw (fun j => (hr.free_le hg j).1)
  have he : ∑ j, w j = 6 / (t * min ζ ζ' ^ 2) := by simp [w]
  rw [he] at hh
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro i _
  by_cases hj : L.slot a.1 = L.slot i.val.1
  · simp only [w,hj,ite_true]
    rw [div_div]
    exact (h.built i).removal_rate (h.stock i) ht hg.1 hg.2.2.1 a
  have hzero : selections (options A F i) (fun u => a ∈ removed u) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu,ha⟩ := mem_selections.mp hu
    have hi := (h.built i).choices _ (Finset.mem_filter.mp hu).1
    exact hj ((mem_square L _ _).mp (Finset.mem_inter.mp (hi.old ha)).2).1
  rw [freq,tally,hzero,Finset.card_empty,Nat.cast_zero,zero_div]
  exact div_nonneg (hw _) (Nat.cast_nonneg _)

end Papers.Paper01.Arrays
