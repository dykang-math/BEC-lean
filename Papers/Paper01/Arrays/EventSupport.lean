module

public import Papers.Paper01.Arrays.ReverseScope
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

open Shared MeasureTheory

variable [Fintype X] [Fintype J]

def reads (A : Problem L) (T : Finset (Finset (P × X))) (z : Anchor P X J T) :=
  radius A.net (core L T z)

omit [Fintype J] in
theorem A1.reads_card (h₁ : A1 L T d o s q) (h₂ : A2 L T q)
    (h₄ : A4 A q) (hs : 10 ≤ s) (hu : q ≤ 1) (z : Anchor P X J T) :
    ((reads A T z).card : ℝ) ≤ s^reachPower d o := by
  have ha := pow_nonneg (by linarith : 0 ≤ s) (power d o)
  apply (radius_card ha (h₁.near_size h₄ hs hu) (core L T z)).trans
  rw [reachPower,pow_mul,pow_succ' (s ^ power d o) 3]
  exact mul_le_mul_of_nonneg_right (h₁.core_size h₂ hs z) (pow_nonneg ha _)

theorem A1.reverse_card (h₁ : A1 L T d o s q) (h₂ : A2 L T q)
    (h₄ : A4 A q) (hs : 10 ≤ s) (hu : q ≤ 1) (i : P × X) :
    ((Finset.univ.filter fun z => i ∈ reads A T z).card : ℝ) ≤ s^reachPower d o := by
  have he : (Finset.univ.filter fun z => i ∈ reads A T z) ⊆
      (radius A.net {i}).biUnion (owners L T) := by
    intro z hz
    obtain ⟨k,hk,hn⟩ := radius_reverse (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨k,hn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have ha := pow_nonneg (by linarith : 0 ≤ s) (power d o)
  have hh := radius_card ha (h₁.near_size h₄ hs hu) {i}
  rw [Finset.card_singleton,Nat.cast_one,one_mul] at hh
  apply (Nat.cast_le.mpr (Finset.card_le_card he)).trans
  apply (union_card_real _ _ (h₁.owners_card h₂ hs)).trans
  apply (mul_le_mul_of_nonneg_right hh ha).trans_eq
  rw [reachPower,pow_mul]
  ring

theorem A1.event_resource (h₁ : A1 L T d o s q) (h₂ : A2 L T q)
    (h₄ : A4 A q) (hs : 10 ≤ s) (hu : q ≤ 1)
    {E : Anchor P X J T → Set (P × X → Bool)}
    (he : ∀ z, Rare A p (core L T z) (3*price q) (E z)) (i : P × X) :
    resourceWeight (reads A T) (fun z => p.law.real (E z)) i ≤
      s ^ reachPower d o * (3*price q) := by
  unfold resourceWeight
  apply (Finset.sum_le_sum (fun z _ => (he z).bound)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (price_pos q).le)
  convert! h₁.reverse_card h₂ h₄ hs hu i using 3
  ext z
  simp

end Papers.Paper01.Arrays
