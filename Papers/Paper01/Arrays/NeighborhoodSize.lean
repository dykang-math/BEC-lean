module

public import Papers.Paper01.Arrays.RoundEvents
public import Papers.Paper01.Arrays.TestHits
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

open Shared

def power (d o : ℕ) := d*2+o+1
def reachPower (d o : ℕ) := power d o * 4

theorem size_power (hs : 10 ≤ s) (d o : ℕ) :
    10*s^d ≤ s^power d o ∧ (s^d)^2 ≤ s^power d o ∧
    3+s^o ≤ s^power d o ∧ 1 ≤ s^power d o := by
  have h₁ : 1 ≤ s := by linarith
  have h₂ : (s^d)^2 ≤ s^power d o := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (by unfold power; omega)
  have h₃ : 10*s^o ≤ s^power d o := by
    rw [mul_comm,power,pow_succ]
    exact mul_le_mul (pow_le_pow_right₀ h₁ (by omega)) hs (by norm_num)
      (pow_nonneg (zero_le_one.trans h₁) _)
  refine ⟨?_,h₂,by linarith only [h₃,one_le_pow₀ h₁ (n := o)],one_le_pow₀ h₁⟩
  rw [mul_comm,power,pow_succ]
  exact mul_le_mul (pow_le_pow_right₀ h₁ (by omega)) hs (by norm_num)
    (pow_nonneg (zero_le_one.trans h₁) _)

theorem A1.core_size (h₁ : A1 L T d o s q) (h₂ : A2 L T q)
    (hs : 10 ≤ s) (z : Anchor P X J T) :
    ((core L T z).card : ℝ) ≤ s ^ power d o := by
  have h₀ : 0 ≤ s := by linarith
  have h := size_power hs d o
  rcases z with l | t | j
  · change ((line L l).card : ℝ) ≤ _
    rw [line_card]
    exact (h₁.1 _).2.trans (le_trans (by linarith only [pow_nonneg h₀ d]) h.1)
  · exact ((h₂ _ t.property).card_le h₁ h₀).trans h.1
  change ((square L j).card : ℝ) ≤ _
  rw [square_card,Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (h₁.1 j).2 2).trans h.2.1

theorem core_pos (L : Layout P X J) (hp : ∀ U ∈ T, U.Nonempty)
    (z : Anchor P X J T) : (core L T z).Nonempty := by
  rcases z with l|t|j
  · apply Finset.card_pos.mp
    change 0 < (line L l).card
    rw [line_card]
    exact Nat.cast_pos.mp (size_pos L _)
  · exact hp _ t.property
  exact (slots_nonempty L j).product (rows_nonempty L j)

theorem A1.near_size (h₁ : A1 L T d o s q) (h₄ : A4 A q)
    (hs : 10 ≤ s) (hu : q ≤ 1) (i : P × X) :
    ((A.net.near i).card : ℝ) ≤ s^power d o := by
  have hb := size_power hs d o
  by_cases hi : i ∈ entries L
  · rw [near_entry A hi,axes]
    have hh := (Finset.card_union_le (col L i.1 ∪ row L i.2) (A.I i)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    apply (Nat.cast_le.mpr hh).trans
    have hc := line_card L (.inr i.1)
    have hr := line_card L (.inl i.2)
    change (col L i.1).card = size L (L.slot i.1) at hc
    change (row L i.2).card = size L (rowIndex L i.2) at hr
    rw [hc,hr,Nat.cast_add,Nat.cast_add]
    have h₀ : 0 ≤ s := by linarith
    apply le_trans _ hb.1
    linarith only [(h₁.1 (L.slot i.1)).2,(h₁.1 (rowIndex L i.2)).2,
      h₄.card_le h₁ h₀ hu hi,pow_nonneg h₀ d]
  rw [near_out A hi,Finset.card_singleton,Nat.cast_one]
  exact hb.2.2.2

end Papers.Paper01.Arrays
