module

public import Papers.Shared.Probability.PairBoxes
public import Papers.Shared.Probability.WeightedPermutation

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

open PermutationStats

universe u
variable {P ι : Type*} {X V : Type u} [Fintype P] [Fintype X] [Fintype V] [Fintype ι]

def boxProb (A : Finset P) (z : PairDraw P X V) :=
  (given Finset.univ).real (box A z : Set (PairDraw P X V))

/-- An upper bound on the weight charged to a resource by averaging
the number of realized boxes visiting the corresponding position. -/
theorem resource_le_visits [Nonempty (PairDraw P X V)]
    (A : ι → Finset P) (z : ι → PairDraw P X V) (a : PairResource P X V) :
    resourceWeight (fun i => resources (pairRecord (A i) (z i)))
        (fun i => boxProb (A i) (z i)) a ≤
      mean Finset.univ (fun w => ∑ i, flag (w ∈ box (A i) (z i) ∧ locate a w ∈ A i)) := by
  rw [mean_sum _ _ (fun i w => flag (w ∈ box (A i) (z i) ∧ locate a w ∈ A i)),
    resourceWeight, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  next hi =>
    rw [mean_flag Finset.univ_nonempty]
    exact given_mono_on Finset.univ_nonempty fun w _ hw => ⟨hw, locate_mem hi hw⟩
  next => exact mean_nonneg Finset.univ_nonempty fun _ => flag_nonneg _

/-- Apply the switching lemma and lopsided local lemma to simultaneous restrictions
of two independent uniform bijections. No bound on the number of boxes is needed. -/
theorem exists_avoiding_boxes [Nonempty (PairDraw P X V)]
    (A : ι → Finset P) (z : ι → PairDraw P X V) {R η : ℝ}
    (hq : ∀ i, boxProb (A i) (z i) ≤ 1 / 4)
    (hsize : ∀ i, 4 * ((A i).card : ℝ) ≤ R)
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hsmall : R * η ≤ 1/4)
    (hvisits : ∀ f : PairDraw P X V → P, Probe f →
      mean Finset.univ (fun w => ∑ i, flag (w ∈ box (A i) (z i) ∧ f w ∈ A i)) ≤ η) :
    ∃ w : PairDraw P X V, ∀ i, w ∉ box (A i) (z i) := by
  obtain ⟨w₀⟩ := ‹Nonempty (PairDraw P X V)›
  let L := bothLists P X V
  let F := fun i => pairRecord (A i) (z i)
  have hr : ∀ b p, (restricted (L b)).card < (L b p).card := by
    intro b p
    have : Nonempty P := ⟨p⟩
    unfold L bothLists
    rw [restricted_full, Finset.card_empty, Finset.card_univ, ← both_card w₀ b]
    exact Fintype.card_pos
  have hv : ∀ i, Valid L (F i) := fun _ => capture_valid _ _
  have hf : Full L := fun _ _ => rfl
  have hs : ∀ i, (resources (F i)).card ≤ ⌊R⌋₊ := by
    intro i
    unfold F
    rw [pairRecord_size]
    exact Nat.le_floor (by push_cast; exact hsize i)
  have hs' := (mul_le_mul_of_nonneg_right (Nat.floor_le hR) hη).trans hsmall
  obtain ⟨σ,hσ⟩ := exists_avoiding_of_resources (L := L) (F := F)
    (both_card w₀) hr hv (fun i => full_positive hf (both_card w₀) (hv i))
    (fun i => (pairRecord_weight (A i) (z i)).le) hq hη hs' hs
    (fun a => (resource_le_visits A z a).trans (hvisits _ (locate_probe a)))
  exact ⟨pairEquiv P X V σ, fun i hi => hσ i ((pairRecord_event _ _ σ).mpr hi)⟩

end Papers.Shared.Listed
