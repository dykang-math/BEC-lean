module

public import Papers.Paper01.Many.UnitSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Coloring
variable {I : Type*} [Fintype I] {t : I → ℕ} {l : ℕ}

/-- An exactly balanced distribution, including the zero population case. -/
structure EvenSpread (t : I → ℕ) (l : ℕ) : Prop where
  sum : ∑ i, t i = l
  near : ∀ i j, t i ≤ t j + 1

theorem spread (l : ℕ) (h : 0 < Fintype.card I) : ∃ t : I → ℕ, EvenSpread t l := by
  let k := Fintype.card I
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq
    ((Nat.mod_lt l h).le.trans_eq (Finset.card_univ (α := I)).symm)
  let t (i : I) := l/k + if i ∈ A then 1 else 0
  refine ⟨t,?_,?_⟩
  · unfold t
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
      Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,ha]
    simpa only [Nat.cast_id] using Nat.div_add_mod l k
  intro i j
  unfold t
  split_ifs <;> omega

theorem EvenSpread.few (h : EvenSpread t l) {z : ℝ} (hz : 0 ≤ z) : FewSmall z t := by
  have he : (Finset.univ.filter fun i => t i + 1 < topSize t) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ =>
      not_lt_of_ge (show topSize t ≤ t i + 1 from Finset.sup_le fun j _ => h.near j i)
  rw [FewSmall,he,Finset.card_empty,Nat.cast_zero]
  exact mul_nonneg hz (Nat.cast_nonneg _)

theorem EvenSpread.not_two (h : EvenSpread t l) (h₂ : l ≠ 2*Fintype.card I)
    (hp : 0 < l) (ht : ∀ i, 0 < t i → t i = 2) : False := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, t i ≠ 0 by rw [h.sum]; exact hp.ne')
  have hi' := ht i (Nat.pos_of_ne_zero hi)
  have hu (j : I) : t j = 2 := ht j (by have := h.near i j; omega)
  apply h₂
  rw [← h.sum]
  simp [hu,mul_comm]

theorem EvenSpread.lower (h : EvenSpread t l) {m r : ℕ}
    (hm : m * Fintype.card I ≤ l + r * Fintype.card I) (i : I) :
    m ≤ t i + r := by
  by_contra! h₀
  have hs : ∑ j, t j < ∑ _ : I, (t i + 1) := by
    exact Finset.sum_lt_sum (fun j _ => h.near j i) ⟨i,Finset.mem_univ _,Nat.lt_succ_self _⟩
  rw [h.sum,Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_comm] at hs
  have he := Nat.mul_le_mul_right (Fintype.card I) h₀
  rw [Nat.succ_eq_add_one,show t i + r + 1 = (t i + 1)+r by omega,Nat.add_mul] at he
  omega

end Papers.Paper01.Many
