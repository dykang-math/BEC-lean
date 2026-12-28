module

public import Papers.Paper01.Arrays.PairVacancies

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}

/-- The row of e and the column of f. -/
def joinEntry (e f : P × X) := (f.1, e.2)

theorem join_square (he : e ∈ square L j) (hf : f ∈ square L j) :
    joinEntry e f ∈ square L j :=
  Finset.mem_product.mpr ⟨(Finset.mem_product.mp hf).1,(Finset.mem_product.mp he).2⟩

theorem Problem.middle_subset (A : Problem L) (M : Finset (P × X)) (ζ ζ' : ℝ) (j : J) :
    A.middle M ζ ζ' j ⊆ M ∩ square L j := by
  intro i hi
  obtain ⟨hM,hb⟩ := Finset.mem_inter.mp hi
  obtain ⟨hp,hx⟩ := Finset.mem_product.mp hb
  exact Finset.mem_inter.mpr ⟨hM,Finset.mem_product.mpr
    ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hx).1⟩⟩

def firstPool (A : Problem L) (M : Finset (P × X)) (j : J) (e : P × X) :=
  (M ∩ square L j).filter fun a => joinEntry e a ∈ A.available M

def lastPool (A : Problem L) (M : Finset (P × X)) (j : J) (e : P × X) :=
  (M ∩ square L j).filter fun b => joinEntry b e ∈ A.available M

def leftPool (A : Problem L) (M : Finset (P × X)) (j : J) (e f : P × X) :=
  (firstPool A M j e).filter fun a => joinEntry a f ∈ A.available M

def rightPool (A : Problem L) (M : Finset (P × X)) (j : J) (e f : P × X) :=
  (lastPool A M j e).filter fun b => joinEntry f b ∈ A.available M

/-- The only loss in passing from the available row to the first pool
comes from still-uncovered columns. -/
theorem row_le_first (A : Problem L) (M : Finset (P × X)) (he : e ∈ square L j) :
    (A.available M ∩ row L e.2).card ≤
      (firstPool A M j e).card + (freeCols L M j).card := by
  have hh : A.available M ∩ row L e.2 ⊆
      (firstPool A M j e).image (joinEntry e) ∪
      (freeCols L M j).image (fun p => (p,e.2)) := by
    intro i hi
    obtain ⟨ha,hr⟩ := Finset.mem_inter.mp hi
    obtain ⟨hv,hx⟩ := (mem_row L _ _).mp hr
    have hp : L.slot i.1 = j := ((mem_entries L _).mp hv).symm.trans
      ((congrArg _ hx).trans ((mem_square L _ _).mp he).2)
    rcases (M ∩ col L i.1).eq_empty_or_nonempty with h0|⟨a,ha'⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i.1,Finset.mem_filter.mpr ⟨(mem_slots L _ _).mpr hp,h0⟩,Prod.ext rfl hx.symm⟩)
    obtain ⟨hm,hc⟩ := Finset.mem_inter.mp ha'
    obtain ⟨hva,hp'⟩ := (mem_col _ _ _).mp hc
    have hb := entry_square L hva
    rw [hp',hp] at hb
    have heq : joinEntry e a = i := Prod.ext hp' hx.symm
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm,hb⟩,heq.symm ▸ ha⟩, heq⟩)
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem col_le_last (A : Problem L) (M : Finset (P × X)) (he : e ∈ square L j) :
    (A.available M ∩ col L e.1).card ≤
      (lastPool A M j e).card + (freeRows L M j).card := by
  have hh : A.available M ∩ col L e.1 ⊆
      (lastPool A M j e).image (fun b => joinEntry b e) ∪
      (freeRows L M j).image (fun x => (e.1,x)) := by
    intro i hi
    obtain ⟨ha,hc⟩ := Finset.mem_inter.mp hi
    obtain ⟨hv,hp⟩ := (mem_col L _ _).mp hc
    have hx : rowIndex L i.2 = j := ((mem_entries L _).mp hv).trans
      ((congrArg _ hp).trans ((mem_square L _ _).mp he).1)
    rcases (M ∩ row L i.2).eq_empty_or_nonempty with h0|⟨b,hb'⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i.2,Finset.mem_filter.mpr ⟨(mem_rows L _ _).mpr hx,h0⟩,Prod.ext hp.symm rfl⟩)
    obtain ⟨hm,hr⟩ := Finset.mem_inter.mp hb'
    obtain ⟨hvb,hx'⟩ := (mem_row _ _ _).mp hr
    have hs := ((mem_entries L _).mp hvb).symm.trans ((congrArg _ hx').trans hx)
    have hb := entry_square L hvb
    rw [hs] at hb
    have heq : joinEntry b e = i := Prod.ext hp.symm hx'
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm,hb⟩,heq.symm ▸ ha⟩, heq⟩)
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

end Papers.Paper01.Arrays
