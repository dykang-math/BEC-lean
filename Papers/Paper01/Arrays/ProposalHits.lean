module

public import Papers.Paper01.Arrays.RoundScale
public import Papers.Shared.Probability.LiveEvent

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}
  {p : Bias (P × X)} {u : P × X → ℝ} {r : ℕ}

attribute [local instance] entryOrder

open Shared Shared.Draws MeasureTheory

def writes (L : Layout P X J) (i : P × X) (x : P × X → Bool) : Finset (P × X) :=
  if i ∈ entries L ∧ x i = true then {i} else ∅

theorem writes_sub (L : Layout P X J) (i : P × X) (x : P × X → Bool) :
    writes L i x ⊆ square L (L.slot i.1) := by
  unfold writes
  split
  next h => exact Finset.singleton_subset_iff.mpr (entry_square L h.1)
  exact Finset.empty_subset _

theorem writes_hit (hs : S ⊆ entries L) (i : P × X) (x : P × X → Bool) :
    (S ∩ writes L i x).Nonempty ↔ i ∈ S ∧ x i = true := by
  unfold writes
  split
  next h => simp [Finset.Nonempty,h.2]
  next h =>
    refine iff_of_false (by simp) ?_
    exact fun hi => h ⟨hs hi.1,hi.2⟩

theorem hit_eq (h₂ : A2 L T q) (t : ↥T) (i : P × X) :
    hitEvents T (writes L) t i = {x | i ∈ t.val ∧ x i = true} := by
  ext x
  exact writes_hit (h₂ _ t.property).1 i x

theorem hit_measurable (h₂ : A2 L T q) (t : ↥T) (i : P × X) :
    MeasurableSet[coordinate (fun _ : P × X => Bool) i] (hitEvents T (writes L) t i) := by
  rw [hit_eq h₂]
  exact coord_event i (V := fun _ : P × X => Bool)
    (U := {v | i ∈ t.val ∧ v = true}) (Set.toFinite _).measurableSet

variable [Fintype X]

theorem Maintained.hit_cost (h : Maintained A T q w)
    (h₂ : A2 L T q) (hr : Round A.net w p) (t : ↥T) :
    ∑ i, p.law.real (hitEvents T (writes L) t i) ≤ 11 := by
  have he (i : P × X) :
      p.law.real (hitEvents T (writes L) t i) = if i ∈ t.val then p.prob i else 0 := by
    rw [hit_eq h₂]
    by_cases hi : i ∈ t.val
    · rw [ite_eq_left hi]
      have hb := p.proposal_prob i
      rw [p.avg_flag] at hb
      simpa [hi] using hb
    simp [hi]
  simp only [he,Finset.sum_ite_mem,Finset.univ_inter]
  exact (Finset.sum_le_sum fun i _ => hr.le_weight i).trans (h.tests _ t.property)

theorem selected_hits (A : Problem L) (hs : S ⊆ entries L) (x : P × X → Bool) :
    selected A.net x ∩ S ⊆ Finset.univ.filter fun i => (S ∩ writes L i x).Nonempty := by
  intro i hi
  obtain ⟨he,hv⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(writes_hit hs _ _).mpr
    ⟨hv,(mem_selected.mp he).1⟩⟩

end Papers.Paper01.Arrays
