module

public import Papers.Paper01.Arrays.Slices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

variable {j : J} {b : ℝ}

def unitCost (L : Layout P X J) (j : J) (b : ℝ) (_ : P × X) := 1/(b * size L j)

def reserveStat (A : Problem L) (S : Finset (P × X)) (j : J) (b : ℝ) :=
  remaining S A.I (unitCost L j b)

theorem unitCost_pos (L : Layout P X J) (j : J) (hb : 0 < b) (i : P × X) :
    0 < unitCost L j b i := one_div_pos.mpr (mul_pos hb (size_pos L j))

theorem A4.incidence_count (h : A4 A q) (hs : S ⊆ square L j) (k : P × X) :
    ((incident S A.I k).card : ℝ) ≤ q^100 * size L j := by
  rcases (incident S A.I k).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (size_pos L _).le
  have hv := A.valid i (Finset.mem_filter.mp hi).2
  apply le_trans _ (h.local_count hv j)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp he
  exact Finset.mem_inter.mpr ⟨A.symm hn,hs hm⟩

theorem A4.incidence_small (h : A4 A q) (hs : S ⊆ square L j) (hq : 0 < q)
    (hu : q ≤ 1) (hb : 0 < b) (k : P × X) :
    incidence S A.I (unitCost L j b) k ≤ q^90/b := by
  unfold incidence unitCost
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (mul_pos hb (size_pos L j)),← mul_assoc,div_mul_cancel₀ _ hb.ne']
  exact (h.incidence_count hs k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hu (by decide)) (size_pos L j).le)

variable [Fintype X]

theorem Maintained.cut_budget (h : Maintained A T q w) (h₄ : A4 A q)
    (hq : 0 < q) (hu : q ≤ 1) (hb : 0 < b)
    (hs : S ⊆ square L j) (hc : (S.card : ℝ) ≤ b * size L j) :
    Budget w S A.I (unitCost L j b) q b where
  nonneg i _ := (unitCost_pos L j hb i).le
  mass := by
    simp only [unitCost,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact ((div_le_one (mul_pos hb (size_pos L j))).mpr hc).trans (by norm_num)
  localWeight i hi := (h.incompat i (square_subset L j (hs hi))).trans (sub_le_self _ hq.le)
  small := h₄.incidence_small hs hq hu hb

theorem Maintained.cut_estimate (h : Maintained A T q w) (h₄ : A4 A q)
    (hq : 0 < q) (hu : q ≤ 1) (hb : 0 < b)
    (hs : S ⊆ square L j) (hc : (S.card : ℝ) ≤ b * size L j)
    {U : Finset (P × X)} (ht : S ⊆ U)
    (p : Bias (P × X)) (u : P × X → ℝ) (r : ℕ) :
    Estimate A w p U q b (fun x => reserveStat A S j b (after A.net u w p r x)) := by
  refine ⟨(h.cut_budget h₄ hq hu hb hs hc).remain A.net p u r,scoped_remaining ?_ _ _ _ _ _⟩
  intro i hi
  apply Finset.Subset.trans _ (near_zone (ht hi) A.net)
  rw [near_entry A (square_subset L j (hs hi))]
  exact Finset.subset_union_right

end Papers.Paper01.Arrays
