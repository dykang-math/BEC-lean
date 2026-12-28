module

public import Papers.Shared.Combinatorics.MatrixSelection

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J : Type*}

def row (A : Finset (I × J)) (i : I) := (A.filter (fun p => p.1 = i)).card
def col (A : Finset (I × J)) (j : J) := (A.filter (fun p => p.2 = j)).card

theorem row_total [Fintype I] (A : Finset (I × J)) : ∑ i, row A i = A.card :=
  (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm

theorem col_total [Fintype J] (A : Finset (I × J)) : ∑ j, col A j = A.card :=
  (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)).symm

theorem row_sum_ones [Fintype J] (A : Finset (I × J)) (i : I) :
    row A i = ∑ j, if (i,j) ∈ A then 1 else 0 := by
  rw [row,← Finset.card_filter]
  apply Finset.card_bij (fun p _ => p.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨hm,rfl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  · intro p hp q hq he
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
  intro j hj
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,rfl⟩,rfl⟩

theorem col_sum_ones [Fintype I] (A : Finset (I × J)) (j : J) :
    col A j = ∑ i, if (i,j) ∈ A then 1 else 0 := by
  rw [col,← Finset.card_filter]
  apply Finset.card_bij (fun p _ => p.1)
  · rintro ⟨a,b⟩ h
    obtain ⟨hm,rfl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  · intro p hp q hq he
    exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  intro i hi
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,rfl⟩,rfl⟩

variable [Fintype I] [Fintype J]

def trim (A : Finset (Option I × Option J)) :=
  Finset.univ.filter (fun p : I × J => (some p.1,some p.2) ∈ A)

theorem mem_trim {A : Finset (Option I × Option J)} {i : I} {j : J} :
    (i,j) ∈ trim A ↔ (some i,some j) ∈ A := by simp [trim]

theorem trim_row (A : Finset (Option I × Option J)) (i : I) :
    row A (some i) = (if (some i,none) ∈ A then 1 else 0) + row (trim A) i := by
  rw [row_sum_ones,Fintype.sum_option,row_sum_ones]
  congr 1
  · by_cases he : (some i,none) ∈ A <;> simp [he]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : (some i,some j) ∈ A <;> simp [mem_trim,he]

theorem trim_col (A : Finset (Option I × Option J)) (j : J) :
    col A (some j) = (if (none,some j) ∈ A then 1 else 0) + col (trim A) j := by
  rw [col_sum_ones,Fintype.sum_option,col_sum_ones]
  congr 1
  · by_cases he : (none,some j) ∈ A <;> simp [he]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : (some i,some j) ∈ A <;> simp [mem_trim,he]

theorem trim_total (A : Finset (Option I × Option J)) (h : (none,none) ∉ A) :
    ∑ i, row A (some i) = col A none + (trim A).card := by
  simp only [trim_row,Finset.sum_add_distrib,row_total]
  rw [col_sum_ones,Fintype.sum_option]
  simp only [ite_eq_right h,zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : (some i,none) ∈ A <;> simp [he]

end Papers.Shared.Rounding
