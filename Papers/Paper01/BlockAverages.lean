module

public import Papers.Paper01.BlockConstruction
public import Papers.Shared.Probability.SampleAverage
public import Papers.Shared.Probability.ProductExposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V]
  {q B B' : ℝ} {A S T : Finset P}

def avg (U : Finset V) (f : V → ℝ) : ℝ := (∑ v ∈ U, f v) / U.card

omit [Fintype V] in
theorem avg_flag (U : Finset V) (R : V → Prop) :
    avg U (fun v => flag (R v)) = ((U.filter R).card : ℝ) / U.card := by
  simp [avg, flag]

omit [Fintype P] in
theorem avg_le_one (f : V → ℝ) (hf : ∀ v, f v ≤ 1) (hv : 0 < (Fintype.card V : ℝ)) :
    avg Finset.univ f ≤ 1 := by
  rw [avg, Finset.card_univ, div_le_iff₀ hv, one_mul]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hf v)

theorem average_mean (h : Scale q (Fintype.card P)) (hA : (q ^ 200)⁻¹ ≤ (A.card : ℝ))
    {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (hu : ∀ v, f v ≤ 1) :
    MeanBound (3 * momentOrder (q ^ 2)) (total (weightedValue (sampleWeight A) f))
      (avg Finset.univ f + q ^ 2) := by
  intro T τ hT
  have hq := h.1
  have hpos : 0 < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA
  have ha (p : P) : sampleWeight A p ≤ q ^ 190 := by
    unfold sampleWeight
    split
    · exact ((inv_le_comm₀ hpos (pow_pos hq 200)).mpr hA).trans
        (pow_le_pow_of_le_one hq.le h.le_one (by decide))
    · positivity
  have hc : (T.card : ℝ) ≤ 3 * (momentOrder (q ^ 2) : ℝ) := by exact_mod_cast hT
  have hF : 0 ≤ ∑ v, f v := Finset.sum_nonneg fun v _ => hf v
  have hsum : ∑ v, f v ≤ (Fintype.card P : ℝ) := by
    rw [Fintype.card_congr τ]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hu v)
  obtain ⟨hl,hm⟩ := h.remaining hc (Nat.cast_nonneg _)
  have hd := linear_denominator_error h.pos (Nat.cast_nonneg _) hl hF
    (by linarith [h.pos])
  have hs := free_mass_le T (sampleWeight_nonneg A)
  rw [sum_sampleWeight (Finset.card_pos.mp (Nat.cast_pos.mp hpos))] at hs
  apply (weightedValue_mean_le T τ (sampleWeight_nonneg A) hf hu).trans
  have hb := div_le_div_of_nonneg_right (mul_le_of_le_one_left hF hs)
    (show 0 ≤ freeSize T by unfold freeSize; linarith)
  refine (add_le_add (fixed_mass_small h ha hT) (hb.trans hd)).trans ?_
  rw [avg, Finset.card_univ, ← Fintype.card_congr τ]
  linarith [h.ratio_small hc, sq_nonneg q]

theorem average_tail (h : Scale q (Fintype.card P)) (hA : (q ^ 200)⁻¹ ≤ (A.card : ℝ))
    {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (hu : ∀ v, f v ≤ 1)
    (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | avg (A.image π) f > avg Finset.univ f + 4 * q ^ 2} ≤
      rate q := by
  have hp := h.pos
  rw [Fintype.card_congr τ] at hp
  have ht := block_tail h (weightedValue_local (sampleWeight_nonneg A) hf)
    (average_mean h hA hf hu) (avg_le_one f hu hp) τ hS
  norm_num only [show (1:ℝ) + 3 = 4 by norm_num] at ht
  apply le_trans _ ht
  apply given_mono_on (prescription_nonempty _ _)
  intro σ _ he
  simp only [Set.mem_ofPred_eq, avg, Finset.card_image_of_injective _ σ.injective,
    sampleAverage_eq] at he ⊢
  exact he

variable {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]

def normalizedT (F : SimpleGraph V) (B : ℝ) (v : V) : ℝ := (t F v : ℝ) / B ^ 2

theorem avg_normalizedT (F : SimpleGraph V) (B : ℝ) :
    avg Finset.univ (normalizedT F B) = averageT F / B ^ 2 := by
  simp only [avg, normalizedT, averageT, Finset.card_univ, div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- A column-side failure includes the forbidden fraction out of each row. -/
def sideFailure (A : Finset P) (F : SimpleGraph V) (B q : ℝ) (R : X → V → Prop) :
    Set ((P ≃ X) × (P ≃ V)) :=
  {z | avg (A.image z.2) (normalizedT F B) > avg Finset.univ (normalizedT F B) + 4 * q ^ 2 ∨
    ∃ x ∈ A.image z.1, avg (A.image z.2) (fun v => flag (R x v)) >
      avg Finset.univ (fun v => flag (R x v)) + 4 * q ^ 2}

theorem sideFailure_bound (h : Scale q (Fintype.card P)) (hA : (q ^ 200)⁻¹ ≤ (A.card : ℝ))
    (hd : (F.maxDegree : ℝ) ≤ B) (hB : 0 < B) (R : X → V → Prop)
    (T : Finset P) (σ : P ≃ X) (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription T σ ×ˢ prescription S τ)).real (sideFailure A F B q R) ≤
      (1 + A.card) * rate q := by
  apply given_product_le (prescription_nonempty _ _) (prescription_nonempty _ _)
  intro ρ _
  have ht := average_tail h hA (f := normalizedT F B)
    (fun v => by unfold normalizedT; positivity)
    (fun v => (div_le_one (pow_pos hB 2)).mpr (t_bound hd v)) τ hS
  let E := fun x : X => {π : P ≃ V | avg (A.image π) (fun v => flag (R x v)) >
    avg Finset.univ (fun v => flag (R x v)) + 4 * q ^ 2}
  have hr : (given (prescription S τ)).real {π | ∃ x ∈ A.image ρ, π ∈ E x} ≤
      (A.image ρ).card * rate q :=
    given_union_bound (prescription_nonempty _ _) _ (A.image ρ) E
      (fun _ he => he) (fun x _ => average_tail h hA (f := fun v => flag (R x v))
        (fun _ => flag_nonneg _) (fun _ => flag_le_one _) τ hS)
  rw [Finset.card_image_of_injective _ ρ.injective] at hr
  rw [add_mul, one_mul]
  exact given_union_two (prescription_nonempty _ _) ht hr

def j1Failure (A : Finset P) (G : SimpleGraph X) (F : SimpleGraph V)
    (B B' q : ℝ) (R : X → V → Prop) : Set ((P ≃ X) × (P ≃ V)) :=
  sideFailure A F B' q R ∪ {z | (z.2,z.1) ∈ sideFailure A G B q (Function.swap R)}

theorem j1_block (h : Scale q (Fintype.card P)) (hA : (q ^ 200)⁻¹ ≤ (A.card : ℝ))
    (hd : (G.maxDegree : ℝ) ≤ B) (hd' : (F.maxDegree : ℝ) ≤ B')
    (hB : 0 < B) (hB' : 0 < B') (R : X → V → Prop)
    (σ : P ≃ X) (τ : P ≃ V) (hT : T.card ≤ 3) (hS : S.card ≤ 3) :
    (given (prescription T σ ×ˢ prescription S τ)).real (j1Failure A G F B B' q R) ≤
      (2 + 2 * A.card) * rate q := by
  have h₁ := sideFailure_bound h hA hd' hB' R T σ τ
    ((Nat.le_succ _).trans (room_for_one h.1 h.2.1 hS))
  have h₂ := sideFailure_bound h hA hd hB (Function.swap R) S τ σ
    ((Nat.le_succ _).trans (room_for_one h.1 h.2.1 hT))
  rw [given_swap (prescription_nonempty _ _) (prescription_nonempty _ _)] at h₂
  exact (given_union_two ((prescription_nonempty _ _).product (prescription_nonempty _ _))
    h₁ h₂).trans_eq (by ring)

end Papers.Paper01.Blocks
