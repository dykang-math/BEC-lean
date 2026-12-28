module

public import Papers.Shared.Combinatorics.IntervalPartition
public import Papers.Paper01.BlockFailures
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {q s ζ ζ' N : ℝ}

theorem graph_scale (hg : GraphParameters s ζ ζ' q) (hs : Real.exp 2 ≤ s) :
    0 < q ∧ q ≤ 1 / 1024 ∧ q ≤ ((Real.log s) ^ 10)⁻¹ := by
  have hl : 2 ≤ Real.log s := (Real.le_log_iff_exp_le
    ((Real.exp_pos 2).trans_le hs)).mpr hs
  have hz : min ζ ζ' ≤ ((Real.log s) ^ 2)⁻¹ := by
    have he := (min_le_left ζ ζ').trans hg.2.1
    rw [Real.rpow_neg (by linarith : 0 ≤ Real.log s), Real.rpow_two] at he
    exact he
  have hm := lt_min hg.1 hg.2.2.1
  have hb := pow_le_pow_left₀ hm.le hz 5
  rw [inv_pow, ← pow_mul] at hb
  rw [hg.2.2.2.2.1]
  refine ⟨pow_pos hm _, hb.trans ?_, hb⟩
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1024)
    (show (1024:ℝ) ≤ Real.log s ^ 10 by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 10 using 1
      norm_num)).trans_eq' (one_div _)

theorem Scale.cap (h : Scale q N) :
    (blockCap q : ℝ) ≤ 4 * (q ^ 200)⁻¹ := by
  have hi := (one_le_inv₀ (pow_pos h.1 200)).mpr (pow_le_one₀ h.1.le h.le_one)
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (q ^ 200)⁻¹)
  unfold blockCap
  push_cast
  linarith

theorem Scale.room (h : Scale q N) : (q ^ 200)⁻¹ ≤ N := by
  have ho := pow_le_pow_of_le_one h.1.le h.le_one (by decide : (201:ℕ) ≤ 2000)
  rw [pow_succ q 200] at ho
  have hq := h.1
  apply le_trans _ h.2.2
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_inv_comm₀ (show 0 < (q ^ 200)⁻¹ * 2 by positivity) (pow_pos hq 2000),
    mul_inv, inv_inv, ← one_div (2:ℝ)]
  exact ho.trans (mul_le_mul_of_nonneg_left h.2.1 (by positivity))

variable {P X V J : Type*} [Fintype P]

/-- The two draws use exactly the same positions and partition. -/
structure Partition (P J : Type*) [Fintype P] (q : ℝ) where
  slot : P → J
  onto : Function.Surjective slot
  lower : ∀ j, ⌈(q ^ 200)⁻¹⌉₊ ≤ (Finset.univ.filter fun p => slot p = j).card
  upper : ∀ j, (Finset.univ.filter fun p => slot p = j).card ≤ blockCap q

def Partition.interval {n : ℕ} (h : Scale q n) :
    Partition (Fin n) (Fin (n / ⌈(q ^ 200)⁻¹⌉₊)) q := by
  let hc : 0 < ⌈(q ^ 200)⁻¹⌉₊ := Nat.ceil_pos.mpr (by have := h.1; positivity)
  let hn := Nat.ceil_le.mpr h.room
  let hp := Shared.Intervals.partition hc hn
  refine ⟨Shared.Intervals.index hc hn, hp.1, ?_, ?_⟩
  · intro j
    apply (hp.2 j).1.trans_eq
    congr 1
    ext
    simp
  · intro j
    apply ((hp.2 j).2.le).trans_eq'
    congr 1
    ext
    simp

def Partition.layout (D : Partition P J q) (σ : P ≃ X) : Layout P X J :=
  ⟨D.slot, σ, D.onto⟩

def Partition.cell (D : Partition P J q) (j : J) : Finset P :=
  Finset.univ.filter fun p => D.slot p = j

theorem Partition.bounds (D : Partition P J q) (j : J) :
    (q ^ 200)⁻¹ ≤ ((D.cell j).card : ℝ) ∧ ((D.cell j).card : ℝ) ≤ blockCap q :=
  ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (D.lower j)), Nat.cast_le.mpr (D.upper j)⟩

end Papers.Paper01.Blocks
