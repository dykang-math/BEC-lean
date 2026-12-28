module

public import Papers.Shared.Combinatorics.MatchingSlots

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J E : Type*} {r : I → ℕ} {c : J → ℕ} {l : E → I} {d : E → J} [Fintype E]

def chosen (e : (Slots r ⊕ E) ≃ (E ⊕ Slots c)) :=
  Finset.univ.filter fun p : E => e (.inr p) ≠ .inl p

variable {e : (Slots r ⊕ E) ≃ (E ⊕ Slots c)}

theorem mem_chosen (p : E) : p ∈ chosen e ↔ e (.inr p) ≠ .inl p := by simp [chosen]

theorem chosen_rows (h : ∀ x, allowed l d x (e x)) (i : I) :
    ((chosen e).filter (fun p => l p = i)).card = r i := by
  let X : Finset (Slots r ⊕ E) := (slotsIn r {i}).disjSum ∅
  let Y : Finset (E ⊕ Slots c) := ((chosen e).filter (fun p => l p = i)).disjSum ∅
  have hh : X.card = Y.card := by
    apply Finset.card_equiv e
    intro x
    have he := h x
    cases hx : e x with
    | inl p =>
      rw [hx] at he
      cases x with
      | inl j =>
        change l p = j.1 at he
        have hp : p ∈ chosen e := (mem_chosen p).mpr fun hf =>
          Sum.inr_ne_inl (e.injective (hf.trans hx.symm))
        simp [X,Y,slotsIn,hp,he]
      | inr q =>
        change p = q at he
        subst q
        simp [X,Y,mem_chosen,hx]
    | inr j =>
      rw [hx] at he
      cases x with
      | inl i => exact (show False from he).elim
      | inr p => simp [X,Y]
  simpa [X,Y,slotsIn_card] using hh.symm

theorem chosen_columns (h : ∀ x, allowed l d x (e x)) (j : J) :
    ((chosen e).filter (fun p => d p = j)).card = c j := by
  let X : Finset (Slots r ⊕ E) := Finset.disjSum ∅ ((chosen e).filter (fun p => d p = j))
  let Y : Finset (E ⊕ Slots c) := Finset.disjSum ∅ (slotsIn c {j})
  have hh : X.card = Y.card := by
    apply Finset.card_equiv e
    intro x
    have he := h x
    cases hx : e x with
    | inl p =>
      rw [hx] at he
      cases x with
      | inl i => simp [X,Y]
      | inr q =>
        change p = q at he
        subst q
        simp [X,Y,mem_chosen,hx]
    | inr k =>
      rw [hx] at he
      cases x with
      | inl i => exact (show False from he).elim
      | inr p =>
        change d p = k.1 at he
        simp [X,Y,mem_chosen,hx,he,slotsIn]
  simpa [X,Y,slotsIn_card] using hh

/-- Integral bipartite demands can be met using any edge at most once. -/
theorem integral_selection [Fintype I] [Fintype J]
    (h : Cuts l d r c) (ht : ∑ i, r i = ∑ j, c j) :
    ∃ A : Finset E, (∀ i, (A.filter fun p => l p = i).card = r i) ∧
      ∀ j, (A.filter fun p => d p = j).card = c j := by
  obtain ⟨e,he⟩ := slots_match h ht
  exact ⟨chosen e,chosen_rows he,chosen_columns he⟩

end Papers.Shared.Rounding
