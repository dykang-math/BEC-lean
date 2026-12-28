module

public import Papers.Shared.Probability.LopsidedLocalLemma

@[expose] public section

namespace Papers.Paper01

open MeasureTheory Papers.Shared
open scoped Classical

universe u v

/-- Lemma 4.3. The ratio is required only when the conditioning event has positive mass. -/
def Lemma43 : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ι : Type v) [Fintype ι] (E : ι → Set Ω) (G : SimpleGraph ι) (p : ι → ℝ),
    (∀ i, MeasurableSet (E i)) →
    (∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ G.Adj i j) →
      0 < μ.real (avoidEvents E S) →
      μ.real (E i ∩ avoidEvents E S) / μ.real (avoidEvents E S) ≤ p i) →
    (∀ i, p i ≤ 1 / 4) →
    (∀ i, ∑ j ∈ G.neighborFinset i, p j ≤ 1 / 4) →
    0 < μ.real (avoidEvents E Finset.univ)

theorem lemma43 : Lemma43.{u, v} := by
  intro Ω _ μ _ ι _ E G p hE hcond hp hsum
  apply lopsided_local_lemma hE _ hp hsum
  intro i S hi hn hS
  rw [cond_real_eq_ratio (measurableSet_avoidEvents hE S)]
  exact hcond i S hi hn hS

end Papers.Paper01
