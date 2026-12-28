module

public import Papers.Paper01.Arrays.TestHits
public import Papers.Paper01.Retention
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats

open Arrays Blocks Shared Shared.Hits MeasureTheory ProbabilityTheory

/-- An explicit finite budget implied by a uniform little-o estimate.
The indexing type may encode all the data, including the variable being charged. -/
theorem eventually_hit_budget {α : Type*} {l : Filter α} {w : α → ℝ} {K : α → ℕ}
    (h : Asymptotics.IsLittleO l w (fun x => (K x : ℝ)⁻¹)) :
    ∀ᶠ x in l, (K x : ℝ) * w x ≤ 1/8 := by
  apply (h.def (by norm_num : (0:ℝ) < 1/8)).mono
  intro x hx
  by_cases hk : K x = 0
  · simp [hk]
  have hk₀ : 0 < (K x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hk₀.le), ← div_eq_mul_inv,
    le_div_iff₀ hk₀] at hx
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (Real.norm_eq_abs _).symm.le)
    hk₀.le).trans hx

/-- Lemma 5.2 with an explicit sufficient budget. The independent sigma
algebras include the information of arbitrary independent random variables. -/
def HitsAt (d o k s₀ : ℕ) (C : ℝ) : Prop :=
  ∀ s : ℝ, (s₀:ℝ) ≤ s → ∀ ζ ζ' q : ℝ,
    ∀ (P X J : Type) [Fintype P] [Fintype X] [Fintype J] (L : Layout P X J)
      (A : Problem L) (T : Finset (Finset (P × X))),
    Hypotheses A T d o s ζ ζ' q →
    ∀ (I B Ω : Type) [Fintype I] [Fintype B] [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (m : I → MeasurableSpace Ω),
    (∀ i, m i ≤ mΩ) → iIndep m μ →
    ∀ (dest : I → J) (add : I → Ω → Finset (P × X)),
    (∀ i ω, add i ω ⊆ square L (dest i)) →
    (∀ t i, MeasurableSet[m i] (hitEvents (enlarged A T) add t i)) →
    (∀ t, (∫⁻ ω, (countHits (hitEvents (enlarged A T) add t) ω : ENNReal) ∂μ).toReal ≤ C) →
    ∀ (E : B → Set Ω) (R : B → Finset I) (K : ℕ), hitLimit s ≤ K → (K:ℝ) ≤ s ^ k →
    (∀ b, 0 < (R b).card ∧ (R b).card ≤ K) → (∀ b, On m (R b) (E b)) →
    (∀ i, (K : ℝ) * resourceWeight R (fun b => μ.real (E b)) i ≤ 1/8) →
    0 < μ.real (success E (enlarged A T) add s)

def Lemma52 : Prop :=
  ∀ (d o k : ℕ) (C : ℝ), ∃ s₀ : ℕ, 0 < s₀ ∧ HitsAt d o k s₀ C

theorem lemma52 : Lemma52 := by
  intro d o k C
  obtain ⟨t,ht,hlarge⟩ := large_threshold C (d * 2 + (d+o+2)) k
  refine ⟨max t ⌈Real.exp 2⌉₊,lt_of_lt_of_le ht (le_max_left _ _),?_⟩
  intro s hs ζ ζ' q P X J _ _ _ L A T h I B Ω _ _ _ μ _ m hm hi dest add ha hu hC
    E R K hl hk hr hE hb
  rw [Nat.cast_max, max_le_iff] at hs
  have h₂ := (Nat.le_ceil (Real.exp 2)).trans hs.2
  exact (h.enlarge h₂).a1.avoid_of_expectation (hlarge s hs.1)
    hm hi hE hu ha hl hk hr hb hC

end Papers.Paper01
