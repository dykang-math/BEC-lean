module

public import Papers.Paper01.Arrays.EntryNetwork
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

/-- The initial weights vanish at forbidden and off-board coordinates. -/
def initial (A : Problem L) (q : ℝ) (i : P × X) :=
  if i ∈ entries L ∧ i ∉ A.forbidden then (1 - 2*q) * entryWeight L i.1 else 0

theorem initial_nonneg (A : Problem L) (hq : q ≤ 1/2) (i : P × X) :
    0 ≤ initial A q i := by
  unfold initial
  split
  · exact mul_nonneg (by linarith) (entryWeight_pos L _).le
  exact le_rfl

theorem initial_le (A : Problem L) (hq : 0 ≤ q) (i : P × X) :
    initial A q i ≤ entryWeight L i.1 := by
  unfold initial
  split
  · exact mul_le_of_le_one_left (entryWeight_pos L _).le (by linarith)
  exact (entryWeight_pos L _).le

theorem initial_total (A : Problem L) (hq : q ≤ 1/2) (S : Finset (P × X)) :
    ∑ i ∈ S, initial A q i ≤ (1 - 2*q) * entryMass L S := by
  rw [entryMass,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold initial
  split
  · exact le_rfl
  exact mul_nonneg (by linarith) (entryWeight_pos L _).le

theorem initial_exact (A : Problem L) (q : ℝ) (hs : S ⊆ entries L) :
    ∑ i ∈ S, initial A q i =
      (1 - 2*q) * (entryMass L S - entryMass L (A.forbidden ∩ S)) := by
  rw [entryMass,entryMass,mul_sub,eq_sub_iff_add_eq,Finset.mul_sum,Finset.mul_sum,
    Finset.inter_comm,← Finset.sum_ite_mem,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hn : i ∈ A.forbidden <;> simp [initial,hs hi,hn]

/-- Consequences of the induction invariants at the beginning of one round. -/
structure Maintained (A : Problem L) (T : Finset (Finset (P × X))) (q : ℝ)
    (w : P × X → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  allowed : ∀ i, 0 < w i → i ∈ entries L ∧ i ∉ A.forbidden
  cap : ∀ i, w i ≤ 2 * (q^3)⁻¹ * entryWeight L i.1
  lines : ∀ l, ∑ i ∈ line L l, w i ≤ 1-q
  incompat : ∀ e ∈ entries L, ∑ i ∈ A.I e, w i ≤ 1-q
  tests : ∀ U ∈ T, ∑ i ∈ U, w i ≤ 11

theorem Maintained.zero_out (h : Maintained A T q w) (hi : i ∉ entries L) : w i = 0 :=
  le_antisymm (le_of_not_gt fun hv => hi (h.allowed i hv).1) (h.nonneg i)

theorem Maintained.sub (h : Maintained A T q w) {U : Finset (P × X)}
    (hs : S ⊆ U) : ∑ i ∈ S, w i ≤ ∑ i ∈ U, w i :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => h.nonneg i

theorem Maintained.scaled (h : Maintained A T q w) (S : Finset (P × X)) :
    ∑ i ∈ S, w i ≤ 2 * (q^3)⁻¹ * entryMass L S := by
  rw [entryMass,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h.cap i

variable [Fintype X]

theorem Maintained.axes (h : Maintained A T q w) (hq : 0 ≤ q) (i : P × X) :
    ∑ k ∈ axes L i, w k ≤ 2 := by
  have hc : ∑ k ∈ col L i.1, w k ≤ 1-q := h.lines (Sum.inr i.1)
  have hr : ∑ k ∈ row L i.2, w k ≤ 1-q := h.lines (Sum.inl i.2)
  unfold Arrays.axes
  apply (union_cost _ _ h.nonneg).trans
  linarith only [hq,hc,hr]

theorem Maintained.load (h : Maintained A T q w) (hq : 0 ≤ q) : Load A.net w := by
  refine ⟨h.nonneg,fun i => ?_⟩
  by_cases hi : i ∈ entries L
  · rw [near_entry A hi]
    apply (union_cost _ _ h.nonneg).trans
    linarith only [hq,h.axes hq i,h.incompat i hi]
  rw [near_out A hi,Finset.sum_singleton,h.zero_out hi]
  norm_num

end Papers.Paper01.Arrays
