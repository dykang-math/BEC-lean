module

public import Papers.Paper01.Arrays.SwitchOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}


variable {g₀ : ↥H → Switch P X}

theorem one_of_projection {α : Type*} [Fintype α] {U : Finset (P × X)}
    (hv : U ⊆ entries L) (π : P × X → α) (x : α) (D : Finset (P × X))
    (hd : ∀ e, e ∈ D ↔ e ∈ entries L ∧ π e = x)
    (hc : U.card ≤ Fintype.card α) (h : ∀ y, y ∈ U.image π) :
    (U ∩ D).card = 1 := by
  have he : U.image π = Finset.univ := Finset.eq_univ_of_forall h
  have hin : Set.InjOn π (U : Set (P × X)) := by
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    rw [he, Finset.card_univ]
    exact hc
  apply le_antisymm
  · apply Finset.card_le_one.mpr
    intro i hi k hk
    obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
    obtain ⟨hk,hk'⟩ := Finset.mem_inter.mp hk
    exact hin hi hk (((hd i).mp hi').2.trans ((hd k).mp hk').2.symm)
  obtain ⟨e,he',hx⟩ := Finset.mem_image.mp (h x)
  exact Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨he',(hd _).mpr ⟨hv he',hx⟩⟩⟩

theorem Ready.one [Fintype X] (h : Ready A M g₀) (hm : matching L M) (hv : A.feasible M)
    (l : X ⊕ P) : (switched M g₀ ∩ line L l).card = 1 := by
  have hs := ((feasible_iff _ _).mp (h.feasible hv)).1
  have hc := h.switched_card hm ((feasible_iff _ _).mp hv).1
  cases l with
  | inl x =>
    rw [Fintype.card_congr L.rows] at hc
    apply one_of_projection hs Prod.snd x _ (fun i => mem_row L i x) hc
    intro y
    exact switched_covers Prod.snd added_snd g₀ (Finset.mem_image.mpr (h.fills.cover_rows y))
  | inr p =>
    apply one_of_projection hs Prod.fst p _ (fun i => mem_col L i p) hc
    intro y
    exact switched_covers Prod.fst added_fst g₀ (Finset.mem_image.mpr (h.fills.cover_cols y))

omit [Fintype P] in
theorem switched_hits (M U : Finset (P × X)) (g₀ : ↥H → Switch P X) :
    (switched M g₀ ∩ U).card ≤ (M ∩ U).card +
      (Finset.univ.filter fun i => (U ∩ added i.val (g₀ i)).Nonempty).card * 4 := by
  let D := Finset.univ.filter fun i => (U ∩ added i.val (g₀ i)).Nonempty
  have hh : switched M g₀ ∩ U ⊆ M ∩ U ∪ D.biUnion (fun i => added i.val (g₀ i)) := by
    intro e he
    obtain ⟨hs,hu⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp hs with hs|hs
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hs).1,hu⟩)
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
      ⟨hi,e,Finset.mem_inter.mpr ⟨hu,he⟩⟩,he⟩)
  apply (Finset.card_le_card hh).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add le_rfl (Finset.card_biUnion_le_card_mul D _ 4
    (fun _ _ => added_card _ _))

/-- Complete all lines simultaneously, allowing at most the prescribed number
of switches to touch each nonempty test. -/
theorem Ready.placement [Fintype X] [Fintype J]
    (h : Ready A M g₀) (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hs : 16 ≤ Real.log s)
    (hh : ∀ U ∈ enlarged A T, (Finset.univ.filter fun i =>
      (U ∩ added i.val (g₀ i)).Nonempty).card ≤ hitLimit s - 1) :
    Placement A T s := by
  refine ⟨switched M g₀,h.feasible hr.feasible,h.one hr.partialMatching hr.feasible,?_⟩
  intro U hu
  rcases U.eq_empty_or_nonempty with h0|hn
  · rw [h0,Finset.inter_empty,Finset.card_empty,Nat.cast_zero]
    exact sq_nonneg _
  have ht := (mem_enlarged A T U).mpr ⟨hn,.inl hu⟩
  have hcard := (switched_hits M U g₀).trans (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ ((hh _ ht).trans (Nat.sub_le _ _))))
  have hh' := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_add,Nat.cast_mul,hitLimit] at hh'
  norm_num only [Nat.cast_ofNat] at hh'
  have hl := Nat.ceil_lt_add_one (show 0 ≤ Real.log s by linarith only [hs])
  linarith only [hh',hl,hr.few _ ht,hs,sq_nonneg (Real.log s - 16)]

end Papers.Paper01.Arrays
