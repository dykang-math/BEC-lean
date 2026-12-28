module

public import Papers.Paper01.ArrayGain
public import Papers.Shared.Probability.ExposeValue

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V] [Fintype J]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {L : Layout P X J} {x : X} {B B' q s : ℝ} {d : ℕ} {S : Finset P}

theorem t_bound (hx : (G.maxDegree : ℝ) ≤ B)
    (x : X) : (t G x : ℝ) ≤ B ^ 2 :=
  (show (t G x : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 by exact_mod_cast t_le_maxDegree_sq G x).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2)

theorem j5_mean (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (hl : Light L q (G.neighborFinset x)) (v : V) :
    MeanBound (3 * momentOrder (q ^ 2)) (fun π => gain L G F π x v)
      ((t G x : ℝ) * t F v / (Fintype.card P : ℝ) ^ 2 + q ^ 2) := by
  obtain ⟨h,hp⟩ := scale_of_z1 hz hq hu
  have hb : ∑ p, weight L (G.neighborFinset x) p ≤ B := by
    rw [weight_degree]
    exact (Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans hz.1
  have hh : mass (kernel G L x) ≤ B ^ 2 := by rw [kernel_mass]; exact t_bound hz.1 x
  have hd (u : V) : ((partners (around F v) u).card : ℝ) ≤ B' :=
    (Nat.cast_le.mpr (around_degree F v u)).trans hz.2.1
  have ht : ((orderedPairs (around F v)).card : ℝ) ≤ B' ^ 2 := by
    rw [around_card]
    exact t_bound hz.2.1 v
  have he := block_pair_mean h (weight_nonneg L _) (weight_le L hq hl) hb
    (kernel_nonneg G L x) (kernel_le G L x) hh (around_symm F v) (around_irrefl F v) hd ht
    ((Nat.cast_nonneg _).trans hz.2.1) hp
  rw [kernel_mass, around_card] at he
  simp only [gain_eq_pairStat]
  exact he

theorem j5_baseline (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (x : X) (v : V) :
    (t G x : ℝ) * t F v / (Fintype.card P : ℝ) ^ 2 ≤ 4 := by
  obtain ⟨h,hp⟩ := scale_of_z1 hz hq hu
  exact (div_le_iff₀ (pow_pos h.pos 2)).mpr
    (kernel_product (t_bound hz.1 x) (t_bound hz.2.1 v) (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hz.1) ((Nat.cast_nonneg _).trans hz.2.1) hp)

/-- J5 for a fixed pair. No conditioning on the event that the pair is an entry. -/
theorem j5_tail (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (hl : Light L q (G.neighborFinset x))
    (v : V) (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | gain L G F π x v >
      (t G x : ℝ) * t F v / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  have hb := j5_mean hz hq hu hl v
  simp only [gain_eq_pairStat] at hb ⊢
  rw [show (7 : ℝ) = 4 + 3 by norm_num]
  exact block_tail (scale_of_z1 hz hq hu).1 (pair_local (kernel_nonneg G L x) (around F v))
    hb (j5_baseline hz hq hu x v) τ hS

theorem j5_entry_failure (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (hl : Light L q (G.neighborFinset x))
    (v : V) (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | inArray L π x v ∧ gain L G F π x v >
      (t G x : ℝ) * t F v / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) :=
  by
    apply le_trans _ (j5_tail hz hq hu hl v τ hS)
    apply given_mono_on (prescription_nonempty _ _)
    exact fun _ _ he => he.2

/-- Select the column by a position, avoiding a factor equal to the order of the graph. -/
theorem j5_at_position (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (hl : Light L q (G.neighborFinset x))
    (p : P) (τ : P ≃ V) (hS : (insert p S).card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | gain L G F π x (π p) >
      (t G x : ℝ) * t F (π p) / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) :=
  given_dynamic τ p (fun v => {π | gain L G F π x v >
    (t G x : ℝ) * t F v / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2}) hS
    (fun v _ ρ h => j5_tail hz hq hu hl v ρ h)

/-- Average the bound over the first bijection, retaining its lightness test as an event. -/
theorem j5_two_draws (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (slot : P → J) (hs : Function.Surjective slot)
    (x : X) (p : P) (T : Finset P) (σ : P ≃ X) (τ : P ≃ V)
    (hS : (insert p S).card ≤ momentOrder (q ^ 2)) :
    (given (prescription T σ ×ˢ prescription S τ)).real {z |
      let A : Layout P X J := ⟨slot, z.1, hs⟩
      Light A q (G.neighborFinset x) ∧ gain A G F z.2 x (z.2 p) >
        (t G x : ℝ) * t F (z.2 p) / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  apply given_product_le (prescription_nonempty _ _) (prescription_nonempty _ _)
  intro ρ _
  let A : Layout P X J := ⟨slot, ρ, hs⟩
  by_cases hl : Light A q (G.neighborFinset x)
  · apply le_trans _ (j5_at_position hz hq hu hl p τ hS)
    apply given_mono_on (prescription_nonempty _ _)
    exact fun _ _ he => he.2
  · refine le_trans (le_of_eq (given_zero_on (prescription_nonempty _ _) ?_)) (Real.exp_pos _).le
    exact fun _ _ he => hl he.1

end Papers.Paper01.Blocks
