module

public import Papers.Shared.Probability.ResidualConditioning
public import Papers.Paper01.FirstFive
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P V : Type*} [Fintype P] [Fintype V] {T S A : Finset P} {q : ℝ}

omit [Fintype P] [Fintype V] in
theorem image_eq_on {σ τ : P ≃ V} (E : Finset P) (h : ∀ p ∈ E, σ p = τ p) :
    E.image σ = E.image τ :=
  Finset.image_congr h

theorem residual_hit_tail (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (ht : T.card ≤ blockCap q) (ha : Disjoint A T) {Z : Finset V}
    (hp : (A.card : ℝ) * Z.card ≤ 1024 * Fintype.card P)
    (τ : P ≃ V) (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription (S ∪ T) τ)).real {σ | ((Z ∩ A.image σ).card : ℝ) > (q ^ 10)⁻¹} ≤
      rate q := by
  have hn : (Fintype.card P : ℝ) / 2 ≤ Fintype.card (Remaining T) := by
    rw [card_remaining, Nat.cast_sub T.card_le_univ]
    have ht' := (Nat.cast_le.mpr ht).trans h.cap_half
    linarith
  let Z' := remainingSet (T.image τ) Z
  let A' := remainingSet T A
  have hp' : (A'.card : ℝ) * Z'.card ≤ 1024 * Fintype.card P :=
    (mul_le_mul (Nat.cast_le.mpr (remainingSet_le _ _))
      (Nat.cast_le.mpr (remainingSet_le _ _)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hp
  have ht' := hit_tail h hu hn hp' (residualMap T τ τ) ((remainingSet_le T _).trans hs)
  rw [← residual_given T τ S] at ht'
  apply le_trans _ ht'
  apply given_mono_on (prescription_nonempty _ _)
  intro σ hσ he
  have hh := residual_hits T τ Z ha (prescription_antitone Finset.subset_union_right τ hσ)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, gt_iff_lt] at he ⊢
  rw [← hh] at he
  apply he.trans_le
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  simpa only [Z', A', Finset.mem_inter, Finset.mem_image] using hv

/-- Reveal a whole cell before choosing the target set. The size restriction
on initial prescriptions applies only to S. -/
theorem revealed_hit_tail (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (ht : T.card ≤ blockCap q) (ha : Disjoint A T) (Z : Finset V → Finset V)
    (hp : ∀ ρ : P ≃ V, (A.card : ℝ) * (Z (T.image ρ)).card ≤ 1024 * Fintype.card P)
    (τ : P ≃ V) (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real
      {σ | ((Z (T.image σ) ∩ A.image σ).card : ℝ) > (q ^ 10)⁻¹} ≤ rate q := by
  apply given_reveal S T τ
  intro ρ _
  apply le_trans _ (residual_hit_tail h hu ht ha (hp ρ) ρ hs)
  apply given_mono_on (prescription_nonempty _ _)
  intro σ hσ he
  have heq := image_eq_on T (mem_prescription.mp
    (prescription_antitone Finset.subset_union_right ρ hσ))
  change ((Z (T.image σ) ∩ A.image σ).card : ℝ) > _ at he
  rw [heq] at he
  exact he

end Papers.Paper01.Blocks
