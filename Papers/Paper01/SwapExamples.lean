module

public import Papers.Paper01.SwapLemma
public import Papers.Shared.Probability.IndependentLists

@[expose] public section

noncomputable section

namespace Papers.Paper01.SwapExamples

open Papers.Shared Papers.Shared.Listed MeasureTheory
open scoped Classical

/-- The four positions and four values are numbered from zero. -/
def fourLists (_ : Unit) (x : Fin 4) : Finset (Fin 4) :=
  if x = 0 then {0, 1} else Finset.univ

def first : Assignment (fun _ : Unit => Fin 4) (fun _ => Fin 4) := ⟨(), 1, 0⟩

def second : Assignment (fun _ : Unit => Fin 4) (fun _ => Fin 4) := ⟨(), 2, 1⟩

theorem four_restricted (a : Unit) : restricted (fourLists a) = {0} := by
  ext x
  rw [mem_restricted, Finset.mem_singleton]
  by_cases hx : x = 0
  · subst x
    simp only [fourLists, ite_true, iff_true]
    intro he
    have h : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := he.symm ▸ Finset.mem_univ _
    simp at h
  · simp [fourLists, hx]

theorem four_large (a : Unit) (x : Fin 4) :
    (restricted (fourLists a)).card < (fourLists a x).card := by
  rw [four_restricted, Finset.card_singleton]
  by_cases hx : x = 0 <;> norm_num [fourLists, hx]

theorem four_valid : Valid fourLists [second, first] := by
  simp [Valid, positions, values, Assignment.pos, Assignment.val, first, second, fourLists]

theorem four_denoms :
    denom fourLists [] first = 3 ∧ denom fourLists [first] second = 2 := by
  have h1 : Valid fourLists [first] := four_valid.1
  have h0 : Valid fourLists [] := True.intro
  simp only [denom, four_restricted, Finset.card_singleton, earlier_card h1, earlier_card h0]
  norm_num [first, second, fourLists]

theorem four_positive : Positive fourLists [second, first] := by
  simp [Positive, four_denoms.1, four_denoms.2]

theorem four_empty : event fourLists [second, first] = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro σ hs
  have h₁ : (σ ()).val 1 = 0 := hs first (by simp)
  have h₂ : (σ ()).val 2 = 1 := hs second (by simp)
  have h := (σ ()).property 0
  simp [fourLists] at h
  rcases h with h | h
  · have he := (σ ()).val.injective (h.trans h₁.symm)
    exact (by decide : (0 : Fin 4) ≠ 1) he
  · have he := (σ ()).val.injective (h.trans h₂.symm)
    exact (by decide : (0 : Fin 4) ≠ 2) he

theorem four_probability :
    Nonempty (Sample fourLists) ∧
    (law (Sample fourLists)).real (event fourLists [second, first]) = 0 ∧
    weight fourLists [second, first] = 1 / 6 := by
  refine ⟨sample_nonempty _ (fun _ => rfl) four_large, ?_, ?_⟩
  · rw [four_empty, measureReal_empty]
  · norm_num [weight, four_denoms.1, four_denoms.2]

/-- Two full components of different sizes, both using their own zero. -/
abbrev Part (b : Bool) := Fin (if b then 2 else 3)

def mixedLists (b : Bool) (_ : Part b) : Finset (Part b) := Finset.univ

def c₁ : Assignment Part Part := ⟨false, 0, 0⟩
def c₂ : Assignment Part Part := ⟨true, 0, 0⟩
def c₃ : Assignment Part Part := ⟨false, 1, 1⟩

theorem separate_tags : c₁.pos ≠ c₂.pos ∧ c₁.val ≠ c₂.val := by
  simp [Assignment.pos, Assignment.val, c₁, c₂]

theorem mixed_valid : Valid mixedLists [c₃, c₂, c₁] := by
  simp [Valid, positions, values, Assignment.pos, Assignment.val, c₁, c₂, c₃, mixedLists]
  exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩

theorem mixed_probability :
    (law (Sample mixedLists)).real (event mixedLists [c₃, c₂, c₁]) = 1 / 12 := by
  have h : Full mixedLists := fun _ _ => rfl
  have : Nonempty (Sample mixedLists) :=
    ⟨fun b => ⟨Equiv.refl _, fun _ => Finset.mem_univ _⟩⟩
  rw [event_prob_full h mixed_valid (full_positive h (fun _ => rfl) mixed_valid)]
  have h₁ : Valid mixedLists [c₂, c₁] := mixed_valid.1
  have h₂ : Valid mixedLists [c₁] := h₁.1
  have h₃ : Valid mixedLists [] := True.intro
  simp only [weight, denom, restricted_eq_empty h, earlier_card h₁, earlier_card h₂,
    earlier_card h₃, h _ _, Finset.card_univ]
  norm_num [Part, c₁, c₂, c₃]

theorem empty_prescription (σ : Sample fourLists) :
    σ ∈ event fourLists [] ∧ weight fourLists [] = 1 ∧ Positive fourLists [] := by
  exact ⟨fun _ h => False.elim (List.not_mem_nil h), rfl, True.intro⟩

theorem empty_family : ∃ σ : Sample fourLists, ∀ i : Empty,
    σ ∉ event fourLists ((fun _ : Empty => [first]) i) :=
  exists_avoiding (F := fun _ : Empty => [first]) (fun _ => rfl) four_large
    (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)

theorem empty_components :
    Nonempty (Sample (fun _ : Empty => fun _ : Fin 0 => (Finset.univ : Finset (Fin 0)))) :=
  sample_nonempty _ (fun _ => rfl) (fun a => nomatch a)

theorem empty_positions :
    Nonempty (Allowed (fun _ : Fin 0 => (Finset.univ : Finset (Fin 0)))) :=
  allowed_nonempty _ rfl (fun x => Fin.elim0 x)

theorem identityFour_mem (a : Unit) (x : Fin 4) : x ∈ fourLists a x := by
  by_cases hx : x = 0 <;> simp [fourLists, hx]

def identityFour : Sample fourLists :=
  fun a => ⟨Equiv.refl _, identityFour_mem a⟩

def restrictedStep : Assignment (fun _ : Unit => Fin 4) (fun _ => Fin 4) := ⟨(), 0, 0⟩

theorem restricted_switch :
    ∃ τ : Sample fourLists, Swapped identityFour τ restrictedStep 1 ∧
      (τ ()).val 0 = 1 ∧ (τ ()).val 1 = 0 := by
  have hw : (1 : Fin 4) ∈ candidates identityFour [] restrictedStep := by
    simp [candidates, blocked, four_restricted, earlier, positions, restrictedStep,
      identityFour, fourLists]
  have hd : Holds identityFour restrictedStep := rfl
  obtain ⟨τ, hs⟩ := exists_swapped _ _ _ (candidate_safe hd hw)
  exact ⟨τ, hs, hs.output hd, (hs.1 1).trans (@Equiv.swap_apply_right (Fin 4)
    (fun x y => Classical.propDecidable (x = y)) 0 1)⟩

theorem identity_candidate :
    (1 : Fin 4) ∈ candidates identityFour [] (⟨(), 1, 1⟩ : Assignment
      (fun _ : Unit => Fin 4) (fun _ => Fin 4)) := by
  simp [candidates, blocked, four_restricted, earlier, positions, identityFour, fourLists]

def third : Assignment (fun _ : Unit => Fin 4) (fun _ => Fin 4) := ⟨(), 3, 2⟩

theorem empty_intermediate :
    Valid fourLists [third, second, first] ∧ Positive fourLists [third, second, first] ∧
    event fourLists [third, second, first] = ∅ := by
  have hd : denom fourLists [second, first] third = 1 := by
    rw [denom, four_restricted, earlier_card four_valid]
    norm_num [third, second, first, fourLists]
  refine ⟨?_, ⟨four_positive, by rw [hd]; decide⟩, ?_⟩
  · simp [Valid, positions, values, Assignment.pos, Assignment.val, third, second, first, fourLists]
  · apply Set.eq_empty_of_forall_notMem
    intro σ h
    have he := (mem_event_cons.mp h).1
    rw [four_empty] at he
    exact he

theorem distinct_components_nonadjacent :
    ¬ (graph (fun b : Bool => if b then [c₂] else [c₁])).Adj false true := by
  simp [graph_adj, positions, values, separate_tags.1, separate_tags.2]

end Papers.Paper01.SwapExamples
