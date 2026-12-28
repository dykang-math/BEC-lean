module

public import Papers.Shared.Combinatorics.Excess

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J E : Type*} {r : I → ℕ} {c : J → ℕ} {l : E → I} {d : E → J} [Fintype E] {w b : E → ℝ}

theorem Margins.restrict (h : Margins l w r) (S : Finset E)
    (hn : ∀ e, w e ≠ 0 → e ∈ S) :
    Margins (fun e : ↥S => l e) (fun e => w e) r := by
  intro i
  rw [Finset.sum_filter,← h i,Finset.sum_filter,
    Finset.sum_coe_sort S (fun e => if l e = i then w e else 0)]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
  simp [show w e = 0 from Classical.byContradiction (fun hp => he (hn e hp))]

theorem Excess.supported [Fintype I] [Fintype J] (h : Excess w b)
    (hl : Margins l w r) (hd : Margins d w c) :
    ∃ A : Finset E, (∀ e ∈ A, 0 < w e) ∧
      (∀ i, (A.filter fun p => l p = i).card = r i) ∧
      ∀ j, (A.filter fun p => d p = j).card = c j := by
  let S := Finset.univ.filter (fun e => 0 < w e)
  have hn (e : E) (he : w e ≠ 0) : e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (h.nonneg e) he.symm⟩
  have ht : Excess (fun e : ↥S => w e) (fun e => b e) := by
    refine ⟨fun e => h.nonneg e,fun e => h.budget e,fun e => h.bound e,?_⟩
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => h.budget e)).trans_lt h.small
  obtain ⟨A,ha,hb⟩ := ht.select (hl.restrict S hn) (hd.restrict S hn)
  refine ⟨A.image Subtype.val,?_,?_,?_⟩
  · intro e he
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp p.property).2
  · intro i
    rw [Finset.filter_image,Finset.card_image_of_injective _ Subtype.val_injective]
    exact ha i
  intro j
  rw [Finset.filter_image,Finset.card_image_of_injective _ Subtype.val_injective]
  exact hb j

variable [Fintype I] [Fintype J]

theorem row_sum (w : I → J → ℝ) (i : I) :
    (∑ p : I × J with p.1 = i, w p.1 p.2) = ∑ j, w i j := by
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  simp

theorem column_sum (w : I → J → ℝ) (j : J) :
    (∑ p : I × J with p.2 = j, w p.1 p.2) = ∑ i, w i j := by
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp

/-- A zero-one matrix on the positive support, retaining the two integral margins. -/
theorem matrix_selection (w b : I → J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hb : ∀ i j, 0 ≤ b i j)
    (hu : ∀ i j, w i j ≤ 1 + b i j) (hs : ∑ i, ∑ j, b i j < 1)
    (hr : ∀ i, ∑ j, w i j = (r i : ℝ)) (hc : ∀ j, ∑ i, w i j = (c j : ℝ)) :
    ∃ A : Finset (I × J), (∀ e ∈ A, 0 < w e.1 e.2) ∧
      (∀ i, (A.filter fun p => p.1 = i).card = r i) ∧
      ∀ j, (A.filter fun p => p.2 = j).card = c j := by
  have hh : Excess (fun p : I × J => w p.1 p.2) (fun p => b p.1 p.2) :=
    ⟨fun _ => hw _ _,fun _ => hb _ _,fun _ => hu _ _,by rw [Fintype.sum_prod_type]; exact hs⟩
  exact hh.supported (l := Prod.fst) (d := Prod.snd)
    (fun i => (row_sum w i).trans (hr i)) (fun j => (column_sum w j).trans (hc j))

end Papers.Shared.Rounding
