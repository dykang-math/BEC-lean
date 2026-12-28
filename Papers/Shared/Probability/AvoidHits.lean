module

public import Papers.Shared.Probability.HitWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Hits

open scoped Classical

open MeasureTheory ProbabilityTheory

variable {Ω I B T : Type*} [Fintype I] {m : I → MeasurableSpace Ω}
  {R : B → Finset I} {E : B → Set Ω} {H : T → I → Set Ω} {l : ℕ}

variable [Fintype B] [Fintype T] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def safe (E : B → Set Ω) (H : T → I → Set Ω) (l : ℕ) : Set Ω :=
  {ω | (∀ b, ω ∉ E b) ∧ ∀ t, countHits (H t) ω < l}

omit [Fintype I] in
theorem resource_sum {J : Type*} [Fintype J] (R : B → Finset I) (R' : J → Finset I)
    (E : B → Set Ω) (E' : J → Set Ω) (μ : Measure Ω) (i : I) :
    resourceWeight (Sum.elim R R') (fun b => μ.real (Sum.elim E E' b)) i =
      resourceWeight R (fun b => μ.real (E b)) i + resourceWeight R' (fun b => μ.real (E' b)) i := by
  simp only [resourceWeight, Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem avoid_extra (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m μ)
    (hE : ∀ b, On m (R b) (E b)) (hH : ∀ t i, MeasurableSet[m i] (H t i))
    {K : ℕ} (hl : 0 < l) (hk : l ≤ K) (hr : ∀ b, 0 < (R b).card ∧ (R b).card ≤ K)
    (hb : ∀ i, (K : ℝ) * resourceWeight R (fun b => μ.real (E b)) i ≤ 1/8)
    (ha : ∀ i, (K : ℝ) * resourceWeight (hitSupport (l := l))
      (fun t => μ.real (extra H t)) i ≤ 1/8) :
    0 < μ.real (safe E H l) := by
  let F : B ⊕ (T × GroupOf I l) → Set Ω := Sum.elim E (extra H)
  let Q : B ⊕ (T × GroupOf I l) → Finset I := Sum.elim R hitSupport
  have ht : ∀ a, On m (Q a) (F a) := by
    rintro (b|⟨t,S⟩)
    · exact hE b
    · exact On.all (hH t) S.val
  have hs : ∀ a, 0 < (Q a).card ∧ (Q a).card ≤ K := by
    rintro (b|⟨_,S⟩)
    · exact hr b
    · change 0 < S.val.card ∧ S.val.card ≤ K
      rw [group_size]
      exact ⟨hl,hk⟩
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hl.trans_le hk
  have hk₀ : (0:ℝ) < K := by linarith
  have hw (i : I) : resourceWeight Q (fun a => μ.real (F a)) i ≤ 1 / 4 / K := by
    rw [le_div_iff₀ hk₀]
    unfold Q F
    rw [resource_sum]
    linarith [hb i, ha i]
  have hp := avoid_on_resources hm hi ht (fun a => Finset.card_pos.mp (hs a).1)
    (fun a => (hs a).2) (by positivity : (0:ℝ) ≤ 1/4/K)
    (div_le_self (by norm_num : (0:ℝ) ≤ 1/4) hk₁)
    (by rw [mul_div_cancel₀ _ hk₀.ne']) hw
  apply hp.trans_le
  refine measureReal_mono ?_
  intro ω hω
  refine ⟨fun b => hω (.inl b) (Finset.mem_univ _), fun t => ?_⟩
  by_contra! h
  obtain ⟨S,hs'⟩ := (hits_iff _ _).mp h
  exact hω (.inr (t,S)) (Finset.mem_univ _) hs'

/-- This finite threshold is uniform in the number of variables and tests. -/
def Large (C : ℝ) (b k : ℕ) (s : ℝ) : Prop :=
  8 ≤ s ∧ Real.exp (((k+b+1 : ℕ):ℝ)+1) * C ≤ Real.log s

theorem large_threshold (C : ℝ) (b k : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s → Large C b k s := by
  let t := Real.exp (((k+b+1 : ℕ):ℝ)+1) * C
  obtain ⟨s₀,hs₀⟩ := exists_nat_gt (max 8 (Real.exp t))
  have h₈ := (le_max_left _ _).trans hs₀.le
  refine ⟨s₀,Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) h₈),fun s hs =>
    ⟨h₈.trans hs,?_⟩⟩
  have hp := (le_max_right _ _).trans (hs₀.le.trans hs)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos t).trans_le hp)).mpr hp

theorem avoid_few_hits (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m μ)
    (hE : ∀ b, On m (R b) (E b)) (hH : ∀ t i, MeasurableSet[m i] (H t i))
    {C s : ℝ} {b k K : ℕ} (hs : Large C b k s)
    (hl : 0 < l) (hn : Real.log s ≤ (l:ℝ)) (hk : l ≤ K) (hu : (K:ℝ) ≤ s ^ k)
    (hr : ∀ j, 0 < (R j).card ∧ (R j).card ≤ K)
    (hb : ∀ i, (K : ℝ) * resourceWeight R (fun j => μ.real (E j)) i ≤ 1/8)
    (hC : ∀ t, ∑ i, μ.real (H t i) ≤ C)
    (ht : ∀ i, ((active μ H i).card : ℝ) ≤ s ^ b) :
    0 < μ.real (safe E H l) := by
  apply avoid_extra hm hi hE hH hl hk hr hb
  intro i
  have h₀ : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have h := hit_charge hi hH (fun t => allHit_power hi (hH t) (hC t) h₀ hs.2 hn) i
  calc
    _ ≤ (K : ℝ) * (((active μ H i).card : ℝ) * (s ^ (k+b+1))⁻¹) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ s ^ k * (s ^ b * (s ^ (k+b+1))⁻¹) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_right (ht i) (by positivity))
        (by positivity) (by positivity)
    _ = 1 / s := by
      rw [← mul_assoc, ← pow_add, pow_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h₀.ne'), one_mul, one_div]
    _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hs.1

/-- Independent measurable random variables provide the sigma algebras directly. -/
theorem avoid_few_hits_of_iIndepFun {Y : I → Type*} [mY : ∀ i, MeasurableSpace (Y i)]
    {f : ∀ i, Ω → Y i} (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f μ)
    (hE : ∀ j, On (fun i => MeasurableSpace.comap (f i) (mY i)) (R j) (E j))
    (hH : ∀ t i, MeasurableSet[MeasurableSpace.comap (f i) (mY i)] (H t i))
    {C s : ℝ} {b k K : ℕ} (hs : Large C b k s)
    (hl : 0 < l) (hn : Real.log s ≤ (l:ℝ)) (hk : l ≤ K) (hu : (K:ℝ) ≤ s ^ k)
    (hr : ∀ j, 0 < (R j).card ∧ (R j).card ≤ K)
    (hb : ∀ i, (K : ℝ) * resourceWeight R (fun j => μ.real (E j)) i ≤ 1/8)
    (hC : ∀ t, ∑ i, μ.real (H t i) ≤ C)
    (ht : ∀ i, ((active μ H i).card : ℝ) ≤ s ^ b) :
    0 < μ.real (safe E H l) :=
  avoid_few_hits (fun i => (hf i).comap_le) hi.iIndep hE hH hs hl hn hk hu hr hb hC ht

end Papers.Shared.Hits
