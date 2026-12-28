module

public import Papers.Shared.Probability.IndependentResources
public import Papers.Shared.Analysis.HitPower

@[expose] public section

noncomputable section

namespace Papers.Shared.Hits

open scoped Classical

open MeasureTheory ProbabilityTheory

variable {Ω I B T : Type*} [Fintype I] {m : I → MeasurableSpace Ω}
  {R : B → Finset I} {E : B → Set Ω} {H : T → I → Set Ω} {l : ℕ}

abbrev GroupOf (I : Type*) [Fintype I] (l : ℕ) :=
  ↥(Finset.univ.powersetCard l : Finset (Finset I))

def allHit (U : I → Set Ω) (S : Finset I) := ⋂ i ∈ S, U i

def countHits (U : I → Set Ω) (ω : Ω) := (Finset.univ.filter fun i => ω ∈ U i).card

theorem group_size (S : GroupOf I l) : S.val.card = l :=
  (Finset.mem_powersetCard.mp S.property).2

omit [Fintype I] in
theorem mem_allHit (U : I → Set Ω) (S : Finset I) (ω : Ω) :
    ω ∈ allHit U S ↔ ∀ i ∈ S, ω ∈ U i := by simp [allHit]

theorem hits_iff (U : I → Set Ω) (ω : Ω) :
    l ≤ countHits U ω ↔ ∃ S : GroupOf I l, ω ∈ allHit U S.val := by
  constructor
  · intro h
    obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq h
    exact ⟨⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩⟩,
      (mem_allHit _ _ _).mpr fun i hi => (Finset.mem_filter.mp (hs hi)).2⟩
  · rintro ⟨S,h⟩
    apply le_trans (group_size S).ge
    exact Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_allHit _ _ _).mp h i hi⟩

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype I] in
theorem allHit_prob (hi : iIndep m μ) {U : I → Set Ω}
    (hu : ∀ i, MeasurableSet[m i] (U i)) (S : Finset I) :
    μ.real (allHit U S) = ∏ i ∈ S, μ.real (U i) := by
  simp only [Measure.real, allHit, hi.meas_biInter (s := U) (S := S) (fun i _ => hu i),
    ENNReal.toReal_prod]

theorem allHit_power (hi : iIndep m μ) {U : I → Set Ω}
    (hu : ∀ i, MeasurableSet[m i] (U i)) {C s : ℝ} {k : ℕ}
    (hC : ∑ i, μ.real (U i) ≤ C) (hs : 0 < s)
    (hl : Real.exp ((k:ℝ)+1) * C ≤ Real.log s) (hn : Real.log s ≤ (l:ℝ)) :
    ∑ S : GroupOf I l, μ.real (allHit U S.val) ≤ (s ^ k)⁻¹ := by
  simp only [allHit_prob hi hu]
  change ∑ S ∈ (Finset.univ.powersetCard l : Finset (Finset I)).attach, (∏ i ∈ S.val, μ.real (U i)) ≤ _
  rw [Finset.sum_attach (f := fun S : Finset I => ∏ i ∈ S, μ.real (U i))]
  exact elementary_power C k hs hl Finset.univ _ (fun i => measureReal_nonneg) hC hn

def hitSupport (t : T × GroupOf I l) := t.2.val

def extra (H : T → I → Set Ω) (t : T × GroupOf I l) := allHit (H t.1) t.2.val

variable [Fintype T]

def active (μ : Measure Ω) (H : T → I → Set Ω) (a : I) : Finset T :=
  Finset.univ.filter fun t => μ.real (H t a) ≠ 0

/-- Only tests that the variable can hit are charged. Zero-probability
intersections may safely be included in the event index. -/
theorem hit_charge (hi : iIndep m μ)
    (hu : ∀ t i, MeasurableSet[m i] (H t i)) {b : ℝ}
    (hb : ∀ t, ∑ S : GroupOf I l, μ.real (allHit (H t) S.val) ≤ b) (a : I) :
    resourceWeight (hitSupport (l := l)) (fun t => μ.real (extra H t)) a ≤
      (active μ H a).card * b := by
  rw [resourceWeight, Finset.sum_filter, Fintype.sum_prod_type, ← nsmul_eq_mul,
    ← Finset.sum_const, active, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro t _
  by_cases ha : μ.real (H t a) = 0
  · rw [ite_eq_right (not_not.mpr ha)]
    apply le_of_eq (Finset.sum_eq_zero ?_)
    intro S _
    split
    next h =>
      exact (allHit_prob hi (hu t) S.val).trans (Finset.prod_eq_zero h ha)
    next => rfl
  · rw [ite_eq_left ha]
    apply le_trans _ (hb t)
    apply Finset.sum_le_sum
    intro S _
    split
    next => exact le_rfl
    next => exact measureReal_nonneg

/-- Expectation of the number of distinct variables contributing at least one hit. -/
theorem expected_count [IsFiniteMeasure μ] {U : I → Set Ω}
    (hu : ∀ i, MeasurableSet (U i)) :
    (∫⁻ ω, (countHits U ω : ENNReal) ∂μ).toReal = ∑ i, μ.real (U i) := by
  have he (ω : Ω) : (countHits U ω : ENNReal) =
      ∑ i, (U i).indicator (1 : Ω → ENNReal) ω := by
    unfold countHits
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : ω ∈ U i <;> simp [h]
  simp_rw [he]
  rw [lintegral_finsetSum _ (f := fun i => (U i).indicator (1 : Ω → ENNReal))
    (fun i _ => measurable_one.indicator (hu i))]
  simp only [lintegral_indicator_one (hu _), ENNReal.toReal_sum (fun i _ => measure_ne_top μ (U i)),
    Measure.real]

end Papers.Shared.Hits
