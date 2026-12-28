module

public import Papers.Shared.Probability.DrawCoordinates

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open MeasureTheory ProbabilityTheory Hits

variable {I : Type*} {V : I → Type*} [m : ∀ i, MeasurableSpace (V i)]
  [∀ i, Fintype (V i)] [∀ i, MeasurableSingletonClass (V i)]
  {i j : I}

abbrev Rule (V : I → Type*) := ∀ i j, V i → V j → Prop

def endpoints (r : I × I) : Finset I := {r.1,r.2}

def pairEvent (R : Rule V) (r : I × I) : Set (∀ i, V i) :=
  {ω | r.1 ≠ r.2 ∧ R r.1 r.2 (ω r.1) (ω r.2)}

variable (R : Rule V)

omit m [∀ i, Fintype (V i)] [∀ i, MeasurableSingletonClass (V i)] in
theorem pair_split (hne : i ≠ j) :
    pairEvent R (i,j) = ⋃ a : V i, {ω | ω i = a} ∩ {ω | R i j a (ω j)} := by
  ext ω
  simp only [pairEvent,Set.mem_ofPred_eq,hne,ne_eq,not_false_eq_true,true_and,
    Set.mem_iUnion,Set.mem_inter_iff]
  exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,e,h⟩ => e.symm ▸ h⟩

omit m [∀ i, Fintype (V i)] [∀ i, MeasurableSingletonClass (V i)] in
theorem pair_diag (i : I) : pairEvent R (i,i) = ∅ := by
  ext
  simp [pairEvent]

theorem pair_on (r : I × I) : On (coordinate V) (endpoints r) (pairEvent R r) := by
  obtain ⟨i,j⟩ := r
  by_cases he : i = j
  · subst j
    rw [pair_diag]
    exact @MeasurableSet.empty _ (⨆ k ∈ (endpoints (i,i) : Set I), coordinate V k)
  rw [pair_split R he]
  apply MeasurableSet.iUnion
  intro a
  have hi : i ∈ (endpoints (i,j) : Set I) := by simp [endpoints]
  have hj : j ∈ (endpoints (i,j) : Set I) := by simp [endpoints]
  have hm (k : I) (hk : k ∈ (endpoints (i,j) : Set I)) :
      coordinate V k ≤ ⨆ k ∈ (endpoints (i,j) : Set I), coordinate V k :=
    le_iSup₂ (f := fun k (_ : k ∈ (endpoints (i,j) : Set I)) => coordinate V k) k hk
  exact (hm i hi _ (coord_event i (V := V) (measurableSet_singleton a))).inter
    (hm j hj _ (coord_event j (V := V) (Set.toFinite {b | R i j a b}).measurableSet))

variable [Fintype I] (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem pair_bound (i j : I) :
    (Measure.pi μ).real (pairEvent R (i,j)) ≤
      ∑ a : V i, (μ i).real {a} * (μ j).real {b | R i j a b} := by
  by_cases he : i = j
  · subst j
    rw [pair_diag,measureReal_empty]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [pair_split R he]
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro a _
  exact (two_coord_prob μ he (measurableSet_singleton a)
    (Set.toFinite {b | R i j a b}).measurableSet).le

theorem pair_sum {x : ℝ} (i : I)
    (h : ∀ a : V i, (∑ j, (μ j).real {b | R i j a b}) ≤ x) :
    (∑ j, (Measure.pi μ).real (pairEvent R (i,j))) ≤ x := by
  apply (Finset.sum_le_sum (fun j _ => pair_bound R μ i j)).trans
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (h a) (measureReal_nonneg (μ := μ i) (s := {a})))).trans
  rw [← Finset.sum_mul,sum_measureReal_singleton,Finset.coe_univ,probReal_univ,one_mul]

end Papers.Shared.Draws
