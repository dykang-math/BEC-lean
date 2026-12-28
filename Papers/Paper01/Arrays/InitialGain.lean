module

public import Papers.Paper01.Arrays.ArrayWeights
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

theorem A4.initial_bound (h : A4 A q) (hq : 0 ≤ q) (hu : q ≤ 1/2)
    (he : e ∈ entries L) :
    ∑ i ∈ A.I e, initial A q i ≤ 1-q := by
  apply (initial_total A hu _).trans
  apply (mul_le_mul_of_nonneg_left (h e he).1 (by linarith : 0 ≤ 1-2*q)).trans
  linarith only [hq, sq_nonneg q]

variable [Fintype X]

theorem A4.initial_neighbors (h : A4 A q) (hq : 0 ≤ q)
    (he : e ∈ entries L) (hi : i ∈ A.I e) :
    ∑ k ∈ A.I e ∩ A.net.near i, initial A q k ≤
      q^100 + entryMass L (A.I e ∩ A.I i) := by
  apply (Finset.sum_le_sum (s := A.I e ∩ A.net.near i)
    (fun k _ => initial_le A hq k)).trans
  have ht : A.I e ∩ A.net.near i ⊆
      (A.I e ∩ square L (L.slot i.1)) ∪ (A.I e ∩ A.I i) := by
    rw [near_entry A (A.valid e hi)]
    intro k hk
    obtain ⟨hk,hm⟩ := Finset.mem_inter.mp hk
    rcases Finset.mem_union.mp hm with ha|ha
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk,axes_square (A.valid e hi) ha⟩)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hk,ha⟩)
  exact (mass_mono L ht).trans
    ((union_cost _ _ (fun k : P × X => (entryWeight_pos L k.1).le)).trans
      (add_le_add ((h e he).2 (L.slot i.1)) le_rfl))

theorem A4.initial_interaction (h : A4 A q) (hq : 0 ≤ q) (hu : q ≤ 1/2)
    (he : e ∈ entries L) :
    interaction A.net (initial A q) (A.I e) (A.I e) ≤ A.gain e + q := by
  have hn := initial_nonneg A hu
  have hw := (h.initial_bound hq hu he).trans (sub_le_self _ hq)
  have hp := pow_le_of_le_one hq (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (by decide : (100:ℕ) ≠ 0)
  calc
    _ ≤ (∑ i ∈ A.I e, (initial A q i * q^100 +
            entryWeight L i.1 * entryMass L (A.I e ∩ A.I i))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      apply (mul_le_mul_of_nonneg_left (h.initial_neighbors hq he hi) (hn i)).trans
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (initial_le A hq i) (mass_nonneg L _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,add_comm]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (pow_nonneg hq _) hw).trans hp)

theorem A4.first_entry (h : A4 A q) (hq : 0 ≤ q) (hu : q ≤ 1/2)
    (hr : Round A.net (initial A q) p) (he : e ∈ entries L) (r : ℕ) :
    θ^2/4 * (1-A.gain e) ≤
      p.avg (fun x => margin (A.I e) (after A.net 0 (initial A q) p r x)) :=
  hr.first_gain hq (h.initial_bound hq hu he) (h.initial_interaction hq hu he) r

end Papers.Paper01.Arrays
