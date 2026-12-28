module

public import Papers.Paper01.Arrays.Enlargement
public import Papers.Shared.Probability.AvoidHits

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Shared Shared.Hits MeasureTheory ProbabilityTheory

variable {P X J I B Ω : Type*} [Fintype P] [Fintype I] [Fintype B]
  {L : Layout P X J} {T : Finset (Finset (P × X))} {d o k K : ℕ}
  {q s C : ℝ} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : I → MeasurableSpace Ω} {E : B → Set Ω} {R : B → Finset I}

/-- A test is hit once by a variable, even when several of its entries are proposed. -/
def hitEvents (T : Finset (Finset (P × X))) (add : I → Ω → Finset (P × X))
    (U : ↥T) (i : I) := {ω | (U.val ∩ add i ω).Nonempty}

def hitLimit (s : ℝ) := ⌈Real.log s⌉₊

def success (E : B → Set Ω) (T : Finset (Finset (P × X)))
    (add : I → Ω → Finset (P × X)) (s : ℝ) := safe E (hitEvents T add) (hitLimit s)

variable {add : I → Ω → Finset (P × X)} {dest : I → J}

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem active_touching (h : ∀ i ω, add i ω ⊆ square L (dest i)) (i : I) :
    (active μ (hitEvents T add) i).card ≤ (touching L T (dest i)).card := by
  apply Finset.card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
  intro U hu
  have hn := (Finset.mem_filter.mp hu).2
  refine Finset.mem_filter.mpr ⟨U.property,?_⟩
  by_contra he
  have hz : hitEvents T add U i = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨e,he'⟩
    obtain ⟨ht,hv⟩ := Finset.mem_inter.mp he'
    exact he ⟨e,Finset.mem_inter.mpr ⟨ht,h i ω hv⟩⟩
  exact hn (by rw [hz,measureReal_empty])

theorem A1.avoid_hits (h₁ : A1 L T d o s q) (hs : Large C (d * 2 + o) k s)
    (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m μ)
    (hE : ∀ j, On m (R j) (E j)) (hH : ∀ t i, MeasurableSet[m i] (hitEvents T add t i))
    (h : ∀ i ω, add i ω ⊆ square L (dest i))
    (hk : hitLimit s ≤ K) (hu : (K:ℝ) ≤ s ^ k)
    (hr : ∀ j, 0 < (R j).card ∧ (R j).card ≤ K)
    (hb : ∀ i, (K : ℝ) * resourceWeight R (fun j => μ.real (E j)) i ≤ 1/8)
    (hC : ∀ t, ∑ i, μ.real (hitEvents T add t i) ≤ C) :
    0 < μ.real (success E T add s) := by
  have hs₁ : 1 < s := lt_of_lt_of_le (by norm_num) hs.1
  apply avoid_few_hits hm hi hE hH hs (Nat.ceil_pos.mpr (Real.log_pos hs₁))
    (Nat.le_ceil _) hk hu hr hb hC
  exact fun i => (Nat.cast_le.mpr (active_touching h i)).trans
    (h₁.touching_le (zero_le_one.trans hs₁.le) _)

theorem A1.avoid_of_expectation (h₁ : A1 L T d o s q) (hs : Large C (d * 2 + o) k s)
    (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m μ)
    (hE : ∀ j, On m (R j) (E j)) (hH : ∀ t i, MeasurableSet[m i] (hitEvents T add t i))
    (h : ∀ i ω, add i ω ⊆ square L (dest i))
    (hk : hitLimit s ≤ K) (hu : (K:ℝ) ≤ s ^ k)
    (hr : ∀ j, 0 < (R j).card ∧ (R j).card ≤ K)
    (hb : ∀ i, (K : ℝ) * resourceWeight R (fun j => μ.real (E j)) i ≤ 1/8)
    (hC : ∀ t, (∫⁻ ω, (countHits (hitEvents T add t) ω : ENNReal) ∂μ).toReal ≤ C) :
    0 < μ.real (success E T add s) := by
  apply h₁.avoid_hits hs hm hi hE hH h hk hu hr hb
  intro t
  rw [← expected_count (fun i => hm i _ (hH t i))]
  exact hC t

omit [Fintype P] [Fintype B] mΩ in
theorem mem_success {ω : Ω} (hl : 0 < hitLimit s) :
    ω ∈ success E T add s ↔
      (∀ j, ω ∉ E j) ∧ ∀ U ∈ T,
        (Finset.univ.filter fun i => (U ∩ add i ω).Nonempty).card ≤ hitLimit s - 1 := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,fun U hu => ?_⟩
    have ht := hb ⟨U,hu⟩
    have hh : countHits (hitEvents T add ⟨U,hu⟩) ω =
        (Finset.univ.filter fun i => (U ∩ add i ω).Nonempty).card := by
      unfold countHits
      congr 1
      ext
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [hh] at ht
    omega
  · rintro ⟨ha,hb⟩
    refine ⟨ha,fun U => ?_⟩
    have ht := hb U.val U.property
    have hh : countHits (hitEvents T add U) ω =
        (Finset.univ.filter fun i => (U.val ∩ add i ω).Nonempty).card := by
      unfold countHits
      congr 1
      ext
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [hh]
    omega

end Papers.Paper01.Arrays
