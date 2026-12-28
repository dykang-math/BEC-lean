module

public import Papers.Paper01.Arrays.OuterChoices
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}


def badLeft (A : Problem L) (M : Finset (P × X)) (ζ ζ' t : ℝ) (j : J) (e : P × X) :=
  (A.middle M ζ ζ' j).filter fun f =>
    ((leftPool A M j e f).card : ℝ) < t * ζ ^ 2 * size L j

theorem FreeBounds.badLeft_cut (h : FreeBounds A M ζ ζ' q c₁ c C j)
    (hm : matching L M) (hv : M ⊆ entries L) (t : ℝ) (e : P × X) :
    c₁ * ζ * (firstPool A M j e).card * (badLeft A M ζ ζ' t j e).card -
      C * q * (size L j : ℝ)^2 ≤
      (badLeft A M ζ ζ' t j e).card * (t * ζ ^ 2 * size L j) := by
  let B := badLeft A M ζ ζ' t j e
  let U := (firstPool A M j e).image Prod.snd
  let V := B.image Prod.fst
  have hu : U ⊆ rowsAt L j := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2).2
  have hv' : V ⊆ A.goodCols ζ j := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2).1
  have huc : U.card = (firstPool A M j e).card :=
    Finset.card_image_iff.mpr ((hm.inj_snd hv).mono
      (fun _ hi => (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1))
  have hvc : V.card = B.card := Finset.card_image_iff.mpr ((hm.inj_fst hv).mono
    (fun _ hi => (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1))
  have hc := h.cutCols U hu V hv'
  rw [huc,hvc] at hc
  have hb : A.available M ∩ (V ×ˢ U) ⊆
      B.biUnion (fun f => (leftPool A M j e f).image fun a => joinEntry a f) := by
    intro i hi
    obtain ⟨hi',hr⟩ := Finset.mem_inter.mp hi
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hr).2
    obtain ⟨f,hf,hf'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hr).1
    have he : joinEntry a f = i := Prod.ext hf' ha'
    exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm ▸ hi'⟩,he⟩⟩
  have hn := (Finset.card_le_card hb).trans Finset.card_biUnion_le
  have hl : ((A.available M ∩ (V ×ˢ U)).card : ℝ) ≤
      (B.card : ℝ) * (t * ζ ^ 2 * size L j) := by
    apply (Nat.cast_le (α := ℝ) |>.mpr hn).trans
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro f hf
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (Finset.mem_filter.mp hf).2.le
  exact hc.trans hl

def badRight (A : Problem L) (M : Finset (P × X)) (ζ ζ' t : ℝ) (j : J) (e : P × X) :=
  (A.middle M ζ ζ' j).filter fun f =>
    ((rightPool A M j e f).card : ℝ) < t * ζ' ^ 2 * size L j

theorem FreeBounds.badRight_cut (h : FreeBounds A M ζ ζ' q c₁ c C j)
    (hm : matching L M) (hv : M ⊆ entries L) (t : ℝ) (e : P × X) :
    c₁ * ζ' * (lastPool A M j e).card * (badRight A M ζ ζ' t j e).card -
      C * q * (size L j : ℝ)^2 ≤
      (badRight A M ζ ζ' t j e).card * (t * ζ' ^ 2 * size L j) := by
  let B := badRight A M ζ ζ' t j e
  let U := (lastPool A M j e).image Prod.fst
  let V := B.image Prod.snd
  have hu : U ⊆ slots L j := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2).1
  have hv' : V ⊆ A.goodRows ζ' j := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2).2
  have huc : U.card = (lastPool A M j e).card :=
    Finset.card_image_iff.mpr ((hm.inj_fst hv).mono
      (fun _ hi => (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1))
  have hvc : V.card = B.card := Finset.card_image_iff.mpr ((hm.inj_snd hv).mono
    (fun _ hi => (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1))
  have hc := h.cutRows V hv' U hu
  rw [huc,hvc] at hc
  have hb : A.available M ∩ (U ×ˢ V) ⊆
      B.biUnion (fun f => (rightPool A M j e f).image fun a => joinEntry f a) := by
    intro i hi
    obtain ⟨hi',hr⟩ := Finset.mem_inter.mp hi
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hr).1
    obtain ⟨f,hf,hf'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hr).2
    have he : joinEntry f a = i := Prod.ext ha' hf'
    exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm ▸ hi'⟩,he⟩⟩
  have hn := (Finset.card_le_card hb).trans Finset.card_biUnion_le
  have hl : ((A.available M ∩ (U ×ˢ V)).card : ℝ) ≤
      (B.card : ℝ) * (t * ζ' ^ 2 * size L j) := by
    apply (Nat.cast_le (α := ℝ) |>.mpr hn).trans
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro f hf
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (Finset.mem_filter.mp hf).2.le
  change _ * _ * _ * (B.card : ℝ) - _ ≤ (B.card : ℝ) * _
  linarith only [hc.trans hl]

end Papers.Paper01.Arrays
