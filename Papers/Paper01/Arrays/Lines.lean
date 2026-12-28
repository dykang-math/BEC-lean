module

public import Papers.Paper01.ArrayGain

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] (L : Layout P X J)

/-- Coordinates are (column, row); the columns are the positions of the layout. -/
def rowIndex (x : X) := L.slot (L.rows.symm x)

def entries : Finset (P × X) :=
  Finset.univ.biUnion fun p => ({p} : Finset P) ×ˢ rowsAt L (L.slot p)

def square (j : J) := slots L j ×ˢ rowsAt L j

def row (x : X) := slots L (rowIndex L x) ×ˢ ({x} : Finset X)

def col (p : P) := ({p} : Finset P) ×ˢ rowsAt L (L.slot p)

def line : X ⊕ P → Finset (P × X) := Sum.elim (row L) (col L)

def lineIndex : X ⊕ P → J := Sum.elim (rowIndex L) L.slot

theorem mem_slots (p : P) (j : J) : p ∈ slots L j ↔ L.slot p = j := by simp [slots]

theorem mem_entries (e : P × X) :
    e ∈ entries L ↔ rowIndex L e.2 = L.slot e.1 := by
  rcases e with ⟨p,x⟩
  simp [entries, mem_rows, rowIndex]

theorem mem_square (e : P × X) (j : J) :
    e ∈ square L j ↔ L.slot e.1 = j ∧ rowIndex L e.2 = j := by
  rw [square, Finset.mem_product, mem_slots, mem_rows, rowIndex]

theorem mem_row (e : P × X) (x : X) :
    e ∈ row L x ↔ e ∈ entries L ∧ e.2 = x := by
  rw [row, Finset.mem_product, mem_slots, Finset.mem_singleton, mem_entries]
  exact and_congr_left (fun hx => by rw [hx, eq_comm])

theorem mem_col (e : P × X) (p : P) :
    e ∈ col L p ↔ e ∈ entries L ∧ e.1 = p := by
  rw [col, Finset.mem_product, Finset.mem_singleton, mem_rows, mem_entries, and_comm]
  exact and_congr_left (fun hp => by rw [hp, rowIndex])

theorem square_subset (j : J) : square L j ⊆ entries L := by
  intro e he
  obtain ⟨hp,hx⟩ := (mem_square L e j).mp he
  exact (mem_entries L e).mpr (hx.trans hp.symm)

theorem entry_square {e : P × X} (he : e ∈ entries L) :
    e ∈ square L (L.slot e.1) :=
  (mem_square L _ _).mpr ⟨rfl,(mem_entries L _).mp he⟩

theorem line_square (l : X ⊕ P) : line L l ⊆ square L (lineIndex L l) := by
  intro e he
  rw [mem_square]
  cases l with
  | inl x =>
    obtain ⟨h,hx⟩ := (mem_row L _ x).mp he
    exact ⟨((mem_entries L _).mp h).symm.trans (congrArg _ hx),congrArg _ hx⟩
  | inr p =>
    obtain ⟨h,hp⟩ := (mem_col L _ p).mp he
    exact ⟨congrArg _ hp, ((mem_entries L _).mp h).trans (congrArg _ hp)⟩

theorem line_card (l : X ⊕ P) : (line L l).card = size L (lineIndex L l) := by
  cases l with
  | inl x => change (row L x).card = size L (rowIndex L x)
             simp [row, size]
  | inr p => change (col L p).card = size L (L.slot p)
             simp [col, rows_card]

theorem square_card (j : J) : (square L j).card = size L j ^ 2 := by
  rw [square, Finset.card_product, rows_card, sq]
  rfl

theorem mass_of_subset {S : Finset (P × X)} {j : J} (hs : S ⊆ square L j) :
    entryMass L S = (S.card : ℝ) / size L j := by
  unfold entryMass
  rw [Finset.sum_congr rfl (g := fun _ => 1 / (size L j : ℝ))
    (fun i hi => by rw [entryWeight, ((mem_square L i j).mp (hs hi)).1]),
    Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem line_mass (l : X ⊕ P) : entryMass L (line L l) = 1 := by
  rw [mass_of_subset L (line_square L l), line_card, div_self (size_pos L _).ne']

theorem square_mass (j : J) : entryMass L (square L j) = size L j := by
  rw [mass_of_subset L (Finset.Subset.refl _), square_card, Nat.cast_pow, sq,
    mul_div_cancel_right₀ _ (size_pos L _).ne']

theorem entryWeight_pos (p : P) : 0 < entryWeight L p :=
  one_div_pos.mpr (size_pos L _)

theorem mass_nonneg (S : Finset (P × X)) : 0 ≤ entryMass L S :=
  Finset.sum_nonneg (fun i _ => (entryWeight_pos L i.1).le)

theorem mass_mono {S T : Finset (P × X)} (h : S ⊆ T) :
    entryMass L S ≤ entryMass L T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (entryWeight_pos L i.1).le)

theorem slots_nonempty (j : J) : (slots L j).Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (size_pos L j))

theorem rows_nonempty (j : J) : (rowsAt L j).Nonempty :=
  (slots_nonempty L j).image L.rows

end Papers.Paper01.Arrays
