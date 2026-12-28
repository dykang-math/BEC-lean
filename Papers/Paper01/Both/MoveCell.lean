module

public import Papers.Paper01.Bijections.TableSides

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Table

variable {I J : Type*} [Fintype I] [Fintype J] {O : I → J → Prop}
  {a b i : I} {j : J}

/-- Transpose two rows in just one column. -/
def move (O : I → J → Prop) (a b : I) (j : J) (i : I) (y : J) : Prop :=
  if y = j then O (Equiv.swap a b i) y else O i y

omit [Fintype J] in
theorem move_column (O : I → J → Prop) (a b : I) (j y : J) :
    (line (Function.swap (move O a b j)) y).card = (line (Function.swap O) y).card := by
  by_cases hy : y = j
  · subst y
    apply Finset.card_bij (fun x _ => Equiv.swap a b x)
    · intro x hx
      simpa [mem_line,Function.swap,move] using hx
    · exact fun _ _ _ _ h => (Equiv.swap a b).injective h
    intro x hx
    exact ⟨Equiv.swap a b x,by simpa [mem_line,Function.swap,move] using hx,by simp⟩
  congr 1
  ext x
  simp [mem_line,Function.swap,move,hy]

omit [Fintype I] in
theorem move_open (ha : ¬ O a j) (hb : O b j) :
    (line (move O a b j) a).card = (line O a).card + 1 := by
  have he : line (move O a b j) a = insert j (line O a) := by
    ext y
    by_cases hy : y = j <;> simp [mem_line,move,hy,hb]
  rw [he,Finset.card_insert_of_notMem (by simpa [mem_line] using ha)]

omit [Fintype I] in
theorem move_close (ha : ¬ O a j) (hb : O b j) :
    (line (move O a b j) b).card + 1 = (line O b).card := by
  have he : line (move O a b j) b = (line O b).erase j := by
    ext y
    by_cases hy : y = j <;> simp [mem_line,move,hy,ha]
  rw [he,Finset.card_erase_add_one (mem_line.mpr hb)]

omit [Fintype I] in
theorem move_other (O : I → J → Prop) (j : J) (ha : i ≠ a) (hb : i ≠ b) :
    line (move O a b j) i = line O i := by
  ext y
  simp [mem_line,move,Equiv.swap_apply_of_ne_of_ne ha hb]

def adjust (t : I → ℕ) (a b i : I) : ℕ := if i = a then 1 else if i = b then 3 else t i

omit [Fintype J] in
theorem adjust_total {t : I → ℕ} (ha : t a = 2) (hb : t b = 2) (hab : a ≠ b) :
    ∑ i, adjust t a b i = ∑ i, t i := by
  have he : ∀ i, adjust t a b i + (if i = a then 1 else 0) =
      t i + (if i = b then 1 else 0) := by
    intro i
    by_cases hi : i = a
    · simp [adjust,hi,ha,hab]
    by_cases hj : i = b <;> simp [adjust,hi,hj,hb,hab.symm]
  have hl := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  simpa [Finset.sum_add_distrib] using hl

end Papers.Paper01.Both
