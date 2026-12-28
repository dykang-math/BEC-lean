module

public import Papers.Paper01.Arrays.Accumulate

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


variable {j : J} {b : ℝ}

theorem Run.reserve (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hs : S ⊆ entries L)
    (j : J) (hb : 0 < b)
    (ht : ∀ u w p r, ∃ z, deviation p q (fun x => reserveStat A S j b
      (after A.net u w p r x)) ⊆ failure A T u w p q ζ ζ' r z) :
    (∑ e ∈ S, unitCost L j b e * (θ^2/4 * (1-A.gain e))) - τ*q^2 ≤
      reserveStat A S j b (past M) := by
  have ha : ∀ e ∈ S, 0 ≤ unitCost L j b e := fun e _ => (unitCost_pos L j hb e).le
  have hq := g.scale.positive.le
  have hu := g.scale.half
  have he := h.lower g le_rfl g.duration.pos (reserveStat A S j b)
    (fun _ => ∑ e ∈ S, unitCost L j b e * (θ^2/4 * (1-A.gain e)))
    (fun hr r => hr.initial_avg (U := A.I) ha hq A.gain
      (fun _ he => g.a4.initial_bound hq hu (hs he))
      (fun _ he => g.a4.initial_interaction hq hu (hs he)) r)
    (fun hr u r => hr.remaining_avg ha A.I u r) ht
  rw [forecast_zero] at he
  exact he

theorem Run.middle (h : Run A T s ζ ζ' q n r M w) (hn : 0 < n) (j : J) :
    1 / size L j * (θ * ∑ i ∈ center A ζ ζ' j, initial A q i) - q^2 ≤
      1 / size L j * ((A.middle M ζ ζ' j).card : ℝ) := by
  induction h with
  | start => exact (Nat.not_lt_zero _ hn).elim
  | @step n r M w p x h t ih =>
    by_cases hz : n = 0
    · subst n
      cases h
      have ht : x ∉ squareBad A (past ∅) (initial A q) p q ζ ζ' r j :=
        t.avoids (.inr (.inr j))
      have hh := (outside_deviation (show x ∉ deviation p q
        (countStat A.net (center A ζ ζ' j) (1 / size L j)) from
        fun hv => ht (Or.inl hv))).1
      rw [t.round.countStat_avg,countStat_eq] at hh
      rw [Finset.empty_union]
      exact hh
    apply (ih (Nat.pos_of_ne_zero hz)).trans
    apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (size_pos L j).le)
    exact Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter Finset.subset_union_left (Finset.Subset.refl _)))

end Papers.Paper01.Arrays
