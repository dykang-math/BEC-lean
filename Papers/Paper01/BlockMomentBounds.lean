module

public import Papers.Paper01.BlockParameterBounds
public import Papers.Shared.Probability.WeightedPairStatistic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P V : Type*} [Fintype P] [Fintype V] {q B B' : ℝ}
  {S : Finset P} {a : P → ℝ} {K : P → P → ℝ} {R : V → V → Prop}

theorem fixed_mass_small (h : Scale q (Fintype.card P))
    (ha : ∀ p, a p ≤ q ^ 190) (hk : S.card ≤ 3 * momentOrder (q ^ 2)) :
    ∑ p ∈ S, a p ≤ q ^ 2 / 64 := by
  calc
    _ ≤ ∑ _p ∈ S, q ^ 190 := Finset.sum_le_sum fun p _ => ha p
    _ = (S.card : ℝ) * q ^ 190 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := h.mass_small (by exact_mod_cast hk)

theorem free_mass_le (S : Finset P) (ha : ∀ p, 0 ≤ a p) :
    ∑ p ∈ Sᶜ, a p ≤ ∑ p, a p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ha p

theorem block_pair_mean (h : Scale q (Fintype.card P))
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ q ^ 190) (hb : ∑ p, a p ≤ B)
    (hk : ∀ p r, 0 ≤ K p r) (hk' : ∀ p r, K p r ≤ a p * a r)
    (hh : mass K ≤ B ^ 2) (hs : ∀ u v, R u v → R v u) (hi : ∀ v, ¬ R v v)
    (hd : ∀ v, ((partners R v).card : ℝ) ≤ B') (ht : ((orderedPairs R).card : ℝ) ≤ B' ^ 2)
    (hd' : 0 ≤ B') (hp : B * B' ≤ 2 * Fintype.card P) :
    MeanBound (3 * momentOrder (q ^ 2)) (pairStat K R)
      (mass K * (orderedPairs R).card / (Fintype.card P : ℝ) ^ 2 + q ^ 2) := by
  intro T τ hT
  have hc : (T.card : ℝ) ≤ 3 * (momentOrder (q ^ 2) : ℝ) := by exact_mod_cast hT
  have h₀ : 0 ≤ B := (Finset.sum_nonneg fun p _ => ha p).trans hb
  have hH : 0 ≤ mass K := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => hk p r
  have hm : 2 ≤ freeSize T := (h.remaining hc (Nat.cast_nonneg _)).2
  exact (pair_mean_le τ hm hk hk' hs hi hd).trans (pair_error h hc (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun p _ => ha p) (fixed_mass_small h ha' hT)
    ((mul_le_mul_of_nonneg_right ((free_mass_le T ha).trans hb) hd').trans hp)
    (mul_nonneg hH (Nat.cast_nonneg _)) (kernel_product hh ht (Nat.cast_nonneg _) h₀ hd' hp))

/-- Transfer the two-position moment theorem to an explicit additive error. -/
theorem block_tail {I : Type*} [Fintype I] {D : I → Finset P} {f : I → (P ≃ V) → ℝ}
    {x c : ℝ} (h : Scale q (Fintype.card P)) (hf : LocalTerms 2 D f)
    (hb : MeanBound (3 * momentOrder (q ^ 2)) (total f) (x + q ^ 2))
    (hx : x ≤ c) (τ : P ≃ V) (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {σ | total f σ > x + (c + 3) * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  have hu := permutation_moment_tail hf (pow_pos h.1 2) h.sq_le hb S τ hs
  exact (given_mono_on (prescription_nonempty _ _) fun _ _ he =>
    lt_of_le_of_lt (tail_allowance h hx) he).trans hu

theorem block_pair_tail (h : Scale q (Fintype.card P))
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ q ^ 190) (hb : ∑ p, a p ≤ B)
    (hk : ∀ p r, 0 ≤ K p r) (hk' : ∀ p r, K p r ≤ a p * a r)
    (hh : mass K ≤ B ^ 2) (hs : ∀ u v, R u v → R v u) (hi : ∀ v, ¬ R v v)
    (hd : ∀ v, ((partners R v).card : ℝ) ≤ B') (ht : ((orderedPairs R).card : ℝ) ≤ B' ^ 2)
    (hd' : 0 ≤ B') (hp : B * B' ≤ 2 * Fintype.card P)
    (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {σ | pairStat K R σ >
      mass K * (orderedPairs R).card / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  have h₀ : 0 ≤ B := (Finset.sum_nonneg fun p _ => ha p).trans hb
  have hx := (div_le_iff₀ (pow_pos h.pos 2)).mpr (kernel_product hh ht (Nat.cast_nonneg _) h₀ hd' hp)
  have he := block_pair_mean h ha ha' hb hk hk' hh hs hi hd ht hd' hp
  rw [show (7 : ℝ) = 4 + 3 by norm_num]
  exact block_tail h (pair_local hk R) he hx τ hS

theorem block_linear_mean (h : Scale q (Fintype.card P))
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ q ^ 190) {Z : Finset V}
    (hp : (∑ p, a p) * Z.card ≤ 8 * Fintype.card P) :
    MeanBound (3 * momentOrder (q ^ 2)) (linearStat a Z)
      ((∑ p, a p) * Z.card / Fintype.card P + q ^ 2) := by
  intro T τ hT
  have hc : (T.card : ℝ) ≤ 3 * (momentOrder (q ^ 2) : ℝ) := by exact_mod_cast hT
  obtain ⟨hl,hm⟩ := h.remaining hc (Nat.cast_nonneg _)
  have he := linear_denominator_error h.pos (Nat.cast_nonneg _) hl
    (mul_nonneg (Finset.sum_nonneg fun p _ => ha p) (Nat.cast_nonneg _)) hp
  apply (linear_mean_le T τ ha Z).trans
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (free_mass_le T ha) (Nat.cast_nonneg Z.card))
    (show 0 ≤ freeSize T by unfold freeSize; linarith)
  refine (add_le_add (fixed_mass_small h ha' hT) (hu.trans he)).trans ?_
  linarith [h.ratio_small hc, sq_nonneg q]

theorem block_linear_tail (h : Scale q (Fintype.card P))
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ q ^ 190) {Z : Finset V}
    (hp : (∑ p, a p) * Z.card ≤ 8 * Fintype.card P)
    (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {σ | linearStat a Z σ >
      (∑ p, a p) * Z.card / Fintype.card P + 11 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  rw [show (11 : ℝ) = 8 + 3 by norm_num]
  exact block_tail h (linear_local_two ha Z) (block_linear_mean h ha ha' hp)
    ((div_le_iff₀ h.pos).mpr hp) τ hS

end Papers.Paper01.Blocks
