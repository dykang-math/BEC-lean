module

public import Papers.Paper01.BlockMomentBounds
public import Papers.Paper01.GraphLemmaStatements
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*}

/-- The first bijection is fixed. The column bijection is sampled separately. -/
structure Layout (P X J : Type*) [Fintype P] where
  slot : P → J
  rows : P ≃ X
  inhabited : Function.Surjective slot

variable [Fintype P] (L : Layout P X J)

def slots (j : J) := Finset.univ.filter fun p => L.slot p = j

def size (j : J) : ℕ := (slots L j).card

def rowsAt (j : J) := (slots L j).image L.rows

def colsAt (π : P ≃ V) (j : J) := (slots L j).image π

def part (U : Finset X) (j : J) := U.filter fun y => L.slot (L.rows.symm y) = j

theorem size_pos (j : J) : 0 < (size L j : ℝ) := by
  obtain ⟨p,hp⟩ := L.inhabited j
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)

theorem rows_card (j : J) : (rowsAt L j).card = size L j :=
  Finset.card_image_of_injective _ L.rows.injective

theorem cols_card (π : P ≃ V) (j : J) : (colsAt L π j).card = size L j :=
  Finset.card_image_of_injective _ π.injective

theorem mem_rows (j : J) (x : X) : x ∈ rowsAt L j ↔ L.slot (L.rows.symm x) = j := by
  rw [rowsAt, Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hp).2
  · exact fun h => ⟨L.rows.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      L.rows.apply_symm_apply x⟩

theorem part_eq (U : Finset X) (j : J) : part L U j = U ∩ rowsAt L j := by
  ext y
  rw [part, Finset.mem_filter, Finset.mem_inter, mem_rows]

theorem sum_slots [Fintype J] (f : P → ℝ) :
    ∑ p, f p = ∑ j, ∑ p ∈ slots L j, f p :=
  (Finset.sum_fiberwise Finset.univ L.slot f).symm

theorem sum_parts [Fintype J] (U : Finset X) (g : X → ℝ) :
    ∑ p, (∑ y ∈ part L U (L.slot p), g y) / (size L (L.slot p) : ℝ) = ∑ y ∈ U, g y := by
  rw [sum_slots L]
  refine Eq.trans ?_ (Finset.sum_fiberwise U (fun y => L.slot (L.rows.symm y)) g)
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _p ∈ slots L j, (∑ y ∈ part L U j, g y) / (size L j : ℝ) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (size_pos L j).ne'

def weight (U : Finset X) (p : P) : ℝ :=
  ((part L U (L.slot p)).card : ℝ) / size L (L.slot p)

theorem weight_nonneg (U : Finset X) (p : P) : 0 ≤ weight L U p := by
  unfold weight
  positivity

theorem sum_weight [Fintype J] (U : Finset X) : ∑ p, weight L U p = (U.card : ℝ) := by
  simpa [weight] using sum_parts L U (fun _ => 1)

/-- Lower block sizes and per-block intersection hypothesis in J4 and J5. -/
def Light (q : ℝ) (U : Finset X) : Prop :=
  ∀ j, (q ^ 200)⁻¹ ≤ (size L j : ℝ) ∧ ((U ∩ rowsAt L j).card : ℝ) ≤ (q ^ 10)⁻¹

theorem weight_le {q : ℝ} {U : Finset X} (hq : 0 < q) (hl : Light L q U) (p : P) :
    weight L U p ≤ q ^ 190 := by
  rw [weight, part_eq]
  exact light_fraction hq (hl _).2 (hl _).1

theorem light_of_ceil {q : ℝ} {U : Finset X}
    (hm : ∀ j, ⌈(q ^ 200)⁻¹⌉₊ ≤ size L j)
    (hu : ∀ j, ((U ∩ rowsAt L j).card : ℝ) ≤ (q ^ 10)⁻¹) : Light L q U :=
  fun j => ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (hm j)), hu j⟩

variable [Fintype X] {G : SimpleGraph X} {F : SimpleGraph V} [Fintype V]
  [DecidableRel G.Adj] [DecidableRel F.Adj] {N d : ℕ} {s q B B' : ℝ}

theorem inv_pow_real (hq : 0 < q) (n : ℕ) : q ^ (-(n : ℝ)) = (q ^ n)⁻¹ := by
  rw [Real.rpow_neg hq.le, Real.rpow_natCast]

theorem scale_of_z1 (hz : GraphZ1 d N s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) : Scale q N ∧ B * B' ≤ 2 * N := by
  have hp : B * B' ≤ 2 * N :=
    hz.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have he : q ^ (-(1000 : ℝ)) = (q ^ 1000)⁻¹ := by
    simp
  have hb : (q ^ 1000)⁻¹ ≤ B := he ▸ hz.2.2.1
  have hd : (q ^ 1000)⁻¹ ≤ B' := he ▸ hz.2.2.2.1
  refine ⟨⟨hq, hu, ?_⟩, hp⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ),
    show q ^ 2000 = q ^ 1000 * q ^ 1000 from pow_add q 1000 1000, mul_inv]
  exact (mul_le_mul hb hd (by positivity) ((by positivity : 0 ≤ (q ^ 1000)⁻¹).trans hb)).trans hp

end Papers.Paper01.Blocks
