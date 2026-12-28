module

public import Papers.Paper01.ArrayGain
public import Papers.Shared.Probability.ExposeValue
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] (L : Layout P X J)

def rectangle [Fintype X] (π : P ≃ V) (U : Finset X) (Z : Finset V) : Finset (P × X) :=
  Finset.univ.filter fun i => i.2 ∈ part L U (L.slot i.1) ∧ π i.1 ∈ Z

theorem rectangle_mem [Fintype X] (π : P ≃ V) (U : Finset X) (Z : Finset V) (p : P) (y : X) :
    (p,y) ∈ rectangle L π U Z ↔ inArray L π y (π p) ∧ y ∈ U ∧ π p ∈ Z := by
  simp only [rectangle, Finset.mem_filter, Finset.mem_univ, true_and, part_eq,
    Finset.mem_inter, inArray, Equiv.symm_apply_apply]
  tauto

theorem rectangle_mass [Fintype X] (π : P ≃ V) (U : Finset X) (Z : Finset V) :
    entryMass L (rectangle L π U Z) = linearStat (weight L U) Z π := by
  unfold entryMass rectangle linearStat total
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  have he : ∑ y : X, (if y ∈ part L U (L.slot p) then entryWeight L p else 0) =
      weight L U p := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, entryWeight,
      ← mul_div_assoc, mul_one, weight]
  by_cases hz : π p ∈ Z
  · simpa [hz, linearTerm, flag] using he
  · simp [hz, linearTerm, flag]

theorem col_count (π : P ≃ V) (Z : Finset V) (j : J) :
    ∑ p ∈ slots L j, flag (π p ∈ Z) = ((Z ∩ colsAt L π j).card : ℝ) := by
  have he : ((slots L j).filter fun p => π p ∈ Z).image π = Z ∩ colsAt L π j := by
    ext v
    rw [Finset.mem_image, Finset.mem_inter, colsAt, Finset.mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(Finset.mem_filter.mp hp).2, p, (Finset.mem_filter.mp hp).1, rfl⟩
    · rintro ⟨hv,p,hp,rfl⟩
      exact ⟨p,Finset.mem_filter.mpr ⟨hp,hv⟩,rfl⟩
  rw [← he, Finset.card_image_of_injective _ π.injective]
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : π p ∈ Z <;> simp [h, flag]

variable [Fintype J]

/-- The block rectangle mass, with a separate denominator for each block. -/
def blockMass (π : P ≃ V) (U : Finset X) (Z : Finset V) : ℝ :=
  ∑ j, ((U ∩ rowsAt L j).card : ℝ) * (Z ∩ colsAt L π j).card / size L j

theorem blockMass_eq (π : P ≃ V) (U : Finset X) (Z : Finset V) :
    blockMass L π U Z = linearStat (weight L U) Z π := by
  unfold blockMass linearStat total
  rw [sum_slots L (linearTerm (weight L U) Z · π)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← col_count, mul_div_right_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by
    rw [linearTerm, weight, part_eq, (Finset.mem_filter.mp hp).2]

theorem blockMass_entries [Fintype X] (π : P ≃ V) (U : Finset X) (Z : Finset V) :
    blockMass L π U Z = entryMass L (rectangle L π U Z) := by
  rw [blockMass_eq, rectangle_mass]

variable [Fintype V] {L} {U : Finset X} {Z : Finset V} {q B B' : ℝ} {S : Finset P}

theorem blockMass_uniform (L : Layout P X J) (τ : P ≃ V) (U : Finset X) (Z : Finset V) :
    mean Finset.univ (fun π => blockMass L π U Z) =
      (U.card : ℝ) * Z.card / Fintype.card P := by
  simp only [blockMass_eq]
  rw [linear_mean_univ τ, sum_weight]

omit [Fintype V] in
theorem rectangle_product (hu : (U.card : ℝ) ≤ 2 * B)
    (hz : (Z.card : ℝ) ≤ 2 * B') {N : ℝ} (hp : B * B' ≤ 2 * N) :
    (U.card : ℝ) * Z.card ≤ 8 * N := by
  have he := mul_le_mul hu hz (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu)
  linarith

theorem j4_mean (h : Scale q (Fintype.card P)) (hl : Light L q U)
    (hu : (U.card : ℝ) ≤ 2 * B) (hz : (Z.card : ℝ) ≤ 2 * B')
    (hp : B * B' ≤ 2 * Fintype.card P) :
    MeanBound (3 * momentOrder (q ^ 2)) (fun π => blockMass L π U Z)
      ((U.card : ℝ) * Z.card / Fintype.card P + q ^ 2) := by
  have he := rectangle_product hu hz hp
  rw [← sum_weight L U] at he ⊢
  simp only [blockMass_eq]
  exact block_linear_mean h (weight_nonneg L _) (weight_le L h.1 hl) he

theorem j4_tail (h : Scale q (Fintype.card P)) (hl : Light L q U)
    (hu : (U.card : ℝ) ≤ 2 * B) (hz : (Z.card : ℝ) ≤ 2 * B')
    (hp : B * B' ≤ 2 * Fintype.card P) (τ : P ≃ V) (hS : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | blockMass L π U Z >
      (U.card : ℝ) * Z.card / Fintype.card P + 11 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  have he := rectangle_product hu hz hp
  rw [← sum_weight L U] at he ⊢
  simp only [blockMass_eq]
  exact block_linear_tail h (weight_nonneg L _) (weight_le L h.1 hl) he τ hS

/-- Reveal π(p) before applying the fixed-set bound. -/
theorem j4_dynamic (h : Scale q (Fintype.card P)) (hl : Light L q U)
    (hu : (U.card : ℝ) ≤ 2 * B) (W : V → Finset V) (hz : ∀ v, ((W v).card : ℝ) ≤ 2 * B')
    (hp : B * B' ≤ 2 * Fintype.card P) (p : P) (τ : P ≃ V)
    (hS : (insert p S).card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | blockMass L π U (W (π p)) >
      (U.card : ℝ) * (W (π p)).card / Fintype.card P + 11 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) :=
  given_dynamic τ p (fun v => {π | blockMass L π U (W v) >
    (U.card : ℝ) * (W v).card / Fintype.card P + 11 * q ^ 2}) hS
    (fun v _ ρ he => j4_tail h hl hu (hz v) hp ρ he)

variable [Fintype X] {G : SimpleGraph X} {F : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel F.Adj] {s : ℝ} {d : ℕ}

theorem j4_neighborhood (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (hl : Light L q U) (hx : (U.card : ℝ) ≤ 2 * B)
    (p : P) (τ : P ≃ V) (hS : (insert p S).card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | blockMass L π U (F.neighborFinset (π p)) >
      (U.card : ℝ) * (F.neighborFinset (π p)).card / Fintype.card P + 11 * q ^ 2} ≤
      Real.exp (-1 / (2 * q ^ 2)) := by
  obtain ⟨h,hp⟩ := scale_of_z1 hz hq hu
  have hd (v : V) : ((F.neighborFinset v).card : ℝ) ≤ 2 * B' := by
    rw [F.card_neighborFinset_eq_degree]
    exact ((Nat.cast_le.mpr (F.degree_le_maxDegree v)).trans hz.2.1).trans
      (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hz.2.1) (by norm_num))
  exact j4_dynamic h hl hx (fun v => F.neighborFinset v) hd hp p τ hS

end Papers.Paper01.Blocks
