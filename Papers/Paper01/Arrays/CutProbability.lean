module

public import Papers.Paper01.Arrays.MiddleBudget
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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

open Shared MeasureTheory

variable [Fintype X] {Φ : (P × X → Bool) → ℝ}
  {F H : Set (P × X → Bool)} {a : ℝ}

def price (q : ℝ) := 2 * Real.exp (-1/(4*q))

theorem price_pos (q : ℝ) : 0 < price q := mul_pos (by norm_num) (Real.exp_pos _)

theorem single_price (hq : 0 < q) :
    2 * Real.exp (-1/(2*q)) ≤ price q := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  field_simp
  norm_num

theorem rectangle_price {m : ℕ} (hm : 1 ≤ m) (hq : 0 < q) (hu : q ≤ 1/16) :
    (4:ℝ)^m * (2*Real.exp (-(m:ℝ)/(2*q))) ≤ price q := by
  have he : (4:ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [mul_left_comm,price]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he m)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith only [hmp,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]

def cuts (L : Layout P X J) (j : J) :=
  (slots L j).powerset ×ˢ (rowsAt L j).powerset

omit [Fintype X] in
theorem cuts_card (L : Layout P X J) (j : J) :
    (cuts L j).card = 4 ^ size L j := by
  rw [cuts,Finset.card_product,Finset.card_powerset,Finset.card_powerset,rows_card,
    show (slots L j).card = size L j from rfl,← mul_pow]
  rfl

omit [Fintype X] in
theorem cut_sub {C : Finset P × Finset X} (hc : C ∈ cuts L j) :
    C.1 ×ˢ C.2 ⊆ square L j := by
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hc
  exact Finset.product_subset_product (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)

structure Rare (A : Problem L) (p : Bias (P × X)) (S : Finset (P × X))
    (v : ℝ) (E : Set (P × X → Bool)) : Prop where
  localEvent : Hits.On (Draws.coordinate (fun _ : P × X => Bool)) (radius A.net S) E
  bound : p.law.real E ≤ v

theorem Rare.union (hf : Rare A p S a F) (hg : Rare A p S b H) :
    Rare A p S (a+b) (F ∪ H) :=
  ⟨MeasurableSet.union hf.localEvent hg.localEvent,
    (measureReal_union_le _ _).trans (add_le_add hf.bound hg.bound)⟩

theorem Rare.mono (hf : Rare A p S a F) (h : a ≤ b) : Rare A p S b F :=
  ⟨hf.localEvent, hf.bound.trans h⟩

theorem Estimate.rare (he : Estimate A w p S q 1 Φ)
    (hr : Round A.net w p) (hq : 0 < q) (hu : q ≤ tailLimit 100) :
    Rare A p S (price q) (deviation p q Φ) :=
  ⟨he.scope.deviation_on ..,(he.control.tail hr hq hu one_pos).trans (single_price hq)⟩

end Papers.Paper01.Arrays
