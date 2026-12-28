module

public import Papers.Shared.Probability.DrawPair

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open MeasureTheory ProbabilityTheory Hits

variable {I : Type*} {V : I → Type*} [m : ∀ i, MeasurableSpace (V i)]
  [∀ i, Fintype (V i)] [∀ i, MeasurableSingletonClass (V i)]
  {i j : I}

theorem endpoints_card (r : I × I) : 0 < (endpoints r).card ∧ (endpoints r).card ≤ 2 := by
  unfold endpoints
  exact ⟨Finset.card_pos.mpr ⟨r.1,Finset.mem_insert_self _ _⟩,
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])⟩

variable [Fintype I]

theorem endpoint_weight (w : I × I → ℝ) (hw : ∀ r, 0 ≤ w r) (i : I) :
    resourceWeight endpoints w i ≤ (∑ j, w (i,j)) + ∑ j, w (j,i) := by
  rw [resourceWeight,Finset.sum_filter,Fintype.sum_prod_type]
  have ha (j k : I) : (if i ∈ endpoints (j,k) then w (j,k) else 0) ≤
      (if i = j then w (j,k) else 0) + (if i = k then w (j,k) else 0) := by
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      simp [endpoints,hj,hk] <;> exact ite_nonneg (hw _) le_rfl
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => ha j k))).trans
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => if i = j then w (j,k) else 0)]
  simp

variable (R : Rule V) (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The two orientations are both charged. Diagonal events are empty. -/
theorem pair_charge (hs : ∀ i j a b, R i j a b → R j i b a)
    (i : I) {x : ℝ} (h : ∀ a : V i, ∑ j, (μ j).real {b | R i j a b} ≤ x) :
    resourceWeight endpoints (fun r => (Measure.pi μ).real (pairEvent R r)) i ≤ 2*x := by
  have he (j : I) : pairEvent R (j,i) = pairEvent R (i,j) := by
    ext ω
    exact ⟨fun h => ⟨Ne.symm h.1,hs _ _ _ _ h.2⟩,fun h => ⟨Ne.symm h.1,hs _ _ _ _ h.2⟩⟩
  apply (endpoint_weight _ (fun _ => measureReal_nonneg) _).trans
  simp only [he,two_mul]
  exact add_le_add (pair_sum R μ i h) (pair_sum R μ i h)

end Papers.Shared.Draws
