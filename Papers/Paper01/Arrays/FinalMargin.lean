module

public import Papers.Paper01.Arrays.Reserve
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}
  {p : Bias (P × X)} {u : P × X → ℝ} {r : ℕ}

attribute [local instance] entryOrder

variable {n τ : ℕ} {x : P × X → Bool} {M N : Finset (P × X)}


omit [Fintype P] in
theorem sum_past (M S : Finset (P × X)) :
    ∑ i ∈ S, past M i = ((M ∩ S).card : ℝ) := by
  calc
    _ = ∑ i ∈ S, (if i ∈ M then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ M <;> simp [past,flag,hi]
    _ = _ := by rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_comm S M]

theorem final_margin (A : Problem L) (M : Finset (P × X)) (he : e ∈ entries L) :
    margin (A.I e) (past M) ≤ past (A.available M) e + past A.forbidden e := by
  rw [margin,sum_past]
  rcases (M ∩ A.I e).eq_empty_or_nonempty with hz|hz
  · rw [hz,Finset.card_empty,Nat.cast_zero,sub_zero,max_eq_left zero_le_one]
    by_cases hf : e ∈ A.forbidden
    · rw [show past A.forbidden e = 1 by simp [past,flag,hf]]
      exact le_add_of_nonneg_left (flag_nonneg _)
    have ha := (mem_available A M e).mpr ⟨he,hf,fun i hi ha =>
      Finset.notMem_empty i (hz ▸ Finset.mem_inter.mpr ⟨hi,ha⟩)⟩
    simp [past,flag,hf,ha]
  have hh : (1:ℝ) ≤ (M ∩ A.I e).card := by exact_mod_cast Finset.card_pos.mpr hz
  rw [max_eq_right (sub_nonpos.mpr hh)]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)

variable [Fintype X]

theorem Run.available (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hs : S ⊆ entries L)
    (j : J) {b : ℝ} (hb : 0 < b)
    (ht : ∀ u w p r, ∃ z, deviation p q (fun x => reserveStat A S j b
      (after A.net u w p r x)) ⊆ failure A T u w p q ζ ζ' r z) :
    θ^2/4 * (∑ e ∈ S, (1-A.gain e)) - q/2 * (b * size L j)
      - ((A.forbidden ∩ S).card : ℝ) ≤ ((A.available M ∩ S).card : ℝ) := by
  have he := h.reserve g hs j hb ht
  have hu := Finset.sum_le_sum (s := S) (fun e hi => final_margin A M (hs hi))
  rw [Finset.sum_add_distrib, sum_past, sum_past] at hu
  have hm := mul_pos hb (size_pos L j)
  unfold reserveStat remaining unitCost at he
  simp only [← Finset.mul_sum] at he
  have hz := mul_le_mul_of_nonneg_left he hm.le
  rw [mul_sub,← mul_assoc, mul_one_div_cancel hm.ne',one_mul,← mul_assoc (b * size L j) (1 / _),
    mul_one_div_cancel hm.ne',one_mul] at hz
  have hc := mul_le_mul_of_nonneg_right g.duration.error hm.le
  linarith only [hc,hz,hu]

end Papers.Paper01.Arrays
