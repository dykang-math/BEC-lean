module

public import Papers.Shared.Probability.WeightedPermutation
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical

open MeasureTheory

variable {P V : Type*} {a : P → ℝ} {K : P → P → ℝ} {R : V → V → Prop} {D : ℝ}

def pairTerm (K : P → P → ℝ) (R : V → V → Prop) (z : P × P) (σ : P ≃ V) : ℝ :=
  K z.1 z.2 * flag (R (σ z.1) (σ z.2))

def pairStat [Fintype P] (K : P → P → ℝ) (R : V → V → Prop) := total (pairTerm K R)

def mass [Fintype P] (K : P → P → ℝ) := ∑ p, ∑ r, K p r

theorem pair_local (hk : ∀ p r, 0 ≤ K p r) (R : V → V → Prop) :
    LocalTerms 2 (fun z : P × P => {z.1, z.2}) (pairTerm K R) := by
  rintro ⟨p,r⟩
  refine ⟨fun _ => mul_nonneg (hk p r) (flag_nonneg _), ?_,
    dependsOn_two p r (fun u v => K p r * flag (R u v))⟩
  exact (Finset.card_insert_le _ _).trans (by simp)

variable [Fintype P] [Fintype V] {S : Finset P}

theorem pair_mean_expansion (S : Finset P) (τ : P ≃ V) (K : P → P → ℝ)
    (R : V → V → Prop) :
    mean (prescription S τ) (pairStat K R) =
      ∑ p, ∑ r, K p r * (given (prescription S τ)).real {σ | R (σ p) (σ r)} := by
  unfold pairStat total
  rw [mean_sum _ _ (pairTerm K R), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  unfold pairTerm
  rw [mean_mul, mean_flag (prescription_nonempty _ _)]

omit [Fintype P] [Fintype V] in
theorem sum_rectangle_le (U W : Finset P) (g : P → P → ℝ) (c : ℝ)
    (hg : ∀ p ∈ U, ∀ r ∈ W, g p r ≤ a p * a r * c) :
    ∑ p ∈ U, ∑ r ∈ W, g p r ≤ (∑ p ∈ U, a p) * (∑ r ∈ W, a r) * c := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun p hp => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (hg p hp)

theorem fixed_pair_le (S : Finset P) (τ : P ≃ V)
    (hk : ∀ p r, 0 ≤ K p r) (hb : ∀ p r, K p r ≤ a p * a r) (R : V → V → Prop) :
    ∑ p ∈ S, ∑ r ∈ S, K p r * (given (prescription S τ)).real {σ | R (σ p) (σ r)}
      ≤ (∑ p ∈ S, a p) ^ 2 := by
  have : IsProbabilityMeasure (given (prescription S τ)) := given_probability (prescription_nonempty _ _)
  rw [sq, ← mul_one ((∑ p ∈ S, a p) * _)]
  exact sum_rectangle_le _ _ _ _ fun p _ r _ => by
    rw [mul_one]
    exact (mul_le_of_le_one_right (hk p r) measureReal_le_one).trans (hb p r)

theorem mixed_pair_le (S : Finset P) (τ : P ≃ V)
    (hk : ∀ p r, 0 ≤ K p r) (hb : ∀ p r, K p r ≤ a p * a r)
    (hd : ∀ v, ((partners R v).card : ℝ) ≤ D) :
    ∑ p ∈ S, ∑ r ∈ Sᶜ, K p r * (given (prescription S τ)).real {σ | R (σ p) (σ r)}
      ≤ (∑ p ∈ S, a p) * (∑ r ∈ Sᶜ, a r) * (D / freeSize S) := by
  refine sum_rectangle_le _ _ _ _ fun p hp r hr => ?_
  have he := given_relation_mixed τ hp (Finset.mem_compl.mp hr) hd
  exact mul_le_mul (hb p r) he measureReal_nonneg ((hk p r).trans (hb p r))

theorem free_pair_le (τ : P ≃ V) (hm : 2 ≤ freeSize S)
    (hk : ∀ p r, 0 ≤ K p r) (hi : ∀ v, ¬ R v v) :
    ∑ p ∈ Sᶜ, ∑ r ∈ Sᶜ, K p r * (given (prescription S τ)).real {σ | R (σ p) (σ r)}
      ≤ mass K * (orderedPairs R).card / (freeSize S * (freeSize S - 1)) := by
  let c := ((orderedPairs R).card : ℝ) / (freeSize S * (freeSize S - 1))
  have hc : 0 ≤ c := div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  rw [mul_div_assoc]
  apply le_trans (b := ∑ p ∈ Sᶜ, ∑ r ∈ Sᶜ, K p r * c)
  · apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left _ (hk p r)
    by_cases he : p = r
    · subst r
      rw [given_relation_diag S τ p hi]
      exact hc
    · exact given_relation_free τ (Finset.mem_compl.mp hp) (Finset.mem_compl.mp hr) he R
  · unfold mass
    simp only [Finset.sum_mul]
    have ho : ∀ p r, 0 ≤ K p r * c := fun p r => mul_nonneg (hk p r) hc
    refine le_trans (Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => ho p r)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => Finset.sum_nonneg fun r _ => ho p r

/-- The two mixed rectangles are bounded separately. The kernel need not be symmetric. -/
theorem pair_mean_le (τ : P ≃ V) (hm : 2 ≤ freeSize S)
    (hk : ∀ p r, 0 ≤ K p r) (hb : ∀ p r, K p r ≤ a p * a r)
    (hs : ∀ u v, R u v → R v u) (hi : ∀ v, ¬ R v v)
    (hd : ∀ v, ((partners R v).card : ℝ) ≤ D) :
    mean (prescription S τ) (pairStat K R) ≤
      (∑ p ∈ S, a p) ^ 2 + 2 * (∑ p ∈ S, a p) * (∑ r ∈ Sᶜ, a r) * D / freeSize S +
      mass K * (orderedPairs R).card / (freeSize S * (freeSize S - 1)) := by
  let g := fun p r => K p r * (given (prescription S τ)).real {σ | R (σ p) (σ r)}
  have left := mixed_pair_le S τ hk hb hd
  have right : ∑ p ∈ Sᶜ, ∑ r ∈ S, g p r ≤
      (∑ p ∈ S, a p) * (∑ r ∈ Sᶜ, a r) * (D / freeSize S) := by
    rw [Finset.sum_comm]
    apply le_trans _ (mixed_pair_le (K := fun p r => K r p) (a := a) S τ
      (fun p r => hk r p) (fun p r => (hb r p).trans_eq (mul_comm _ _)) hd)
    apply Finset.sum_le_sum
    intro r _
    apply Finset.sum_le_sum
    intro p _
    exact mul_le_mul_of_nonneg_left
      (given_mono_on (prescription_nonempty _ _) fun _ _ h => hs _ _ h) (hk p r)
  rw [pair_mean_expansion]
  have he : ∑ p, ∑ r, g p r = ((∑ p ∈ S, ∑ r ∈ S, g p r) +
      (∑ p ∈ S, ∑ r ∈ Sᶜ, g p r)) + ((∑ p ∈ Sᶜ, ∑ r ∈ S, g p r) +
      (∑ p ∈ Sᶜ, ∑ r ∈ Sᶜ, g p r)) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_add_sum_compl]
  exact he.trans_le ((add_le_add (add_le_add (fixed_pair_le S τ hk hb R) left)
    (add_le_add right (free_pair_le τ hm hk hi))).trans_eq (by ring))

end Papers.Shared.PermutationStats
