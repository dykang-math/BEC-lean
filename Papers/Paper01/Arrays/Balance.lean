module

public import Papers.Paper01.Arrays.Schedule
public import Papers.Paper01.Arrays.PartialChoice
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

variable [Fintype X]

/-- Quantities that must be kept small at the end of every round. -/
structure Balance (A : Problem L) (T : Finset (Finset (P × X))) (q : ℝ)
    (n : ℕ) (M : Finset (P × X)) (w : P × X → ℝ) : Prop where
  choice : PartialChoice A M
  nonneg : ∀ i, 0 ≤ w i
  good : ∀ i, 0 < w i → i ∈ entries L ∧ i ∉ A.forbidden
  outside : ∀ i, 0 < w i → ∀ k ∈ M, k ∉ A.net.near i
  growth : ∀ i, w i ≤ ((ρ^n)^3)⁻¹ * entryWeight L i.1
  lines : ∀ l, (∑ i ∈ line L l, w i) ≤ (∑ i ∈ line L l, initial A q i) + n*q^2
  tests : ∀ S ∈ T, (∑ i ∈ S, w i) ≤ (∑ i ∈ S, initial A q i) + n*q^2

omit [Fintype X] in
theorem Balance.start (A : Problem L) (T : Finset (Finset (P × X))) (hq : 0 ≤ q)
    (hu : q ≤ 1/2) : Balance A T q 0 ∅ (initial A q) := by
  refine ⟨⟨by simp,by simp⟩,initial_nonneg A hu,?_,by simp,?_,by simp,by simp⟩
  · intro i hi
    by_contra he
    simp [initial,he] at hi
  intro i
  simpa using initial_le A hq i

omit [Fintype X] in
theorem Balance.maintained (h : Balance A T q n M w) (hg : Schedule s q τ)
    (hn : n ≤ τ) (h₂ : A2 L T q) (h₄ : A4 A q)
    (hi : ∀ e ∈ entries L, (A.I e).Nonempty → A.I e ∈ T)
    (hq : 0 < q) (hu : q ≤ 1/2) : Maintained A T q w := by
  have ht : (n:ℝ)*q^2 ≤ q/2 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (sq_nonneg _)).trans hg.error
  refine ⟨h.nonneg,h.good,fun i => (h.growth i).trans (mul_le_mul_of_nonneg_right
    (hg.factor hq hn) (entryWeight_pos L i.1).le),?_,?_,?_⟩
  · intro l
    have he := initial_total A hu (line L l)
    rw [line_mass] at he
    linarith only [h.lines l,ht,he,hq]
  · intro i he
    rcases (A.I i).eq_empty_or_nonempty with hz|hz
    · rw [hz,Finset.sum_empty]; linarith only [hu]
    have hb := (initial_total A hu (A.I i)).trans
      (mul_le_mul_of_nonneg_left (h₄ i he).1 (by linarith only [hu]))
    linarith only [h.tests _ (hi i he hz),hb,ht,sq_nonneg q]
  intro S hs
  have hb := (initial_total A hu S).trans
    (mul_le_mul_of_nonneg_left (h₂ S hs).2.1 (by linarith only [hu]))
  linarith only [h.tests S hs,hb,ht,hq]

end Papers.Paper01.Arrays
