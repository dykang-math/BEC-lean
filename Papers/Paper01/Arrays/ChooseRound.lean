module

public import Papers.Paper01.Arrays.ProposalHits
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

open Shared MeasureTheory

variable [Fintype X] [Fintype J]

open Shared.Draws

/-- The same proposal vector must pass all checks and the hit restriction. -/
structure Step (A : Problem L) (T : Finset (Finset (P × X))) (s ζ ζ' q : ℝ)
    (u w : P × X → ℝ) (r : ℕ) (p : Bias (P × X)) (x : P × X → Bool) : Prop where
  round : Round A.net w p
  support : 0 < p.mass x
  avoids : ∀ z, x ∉ failure A T u w p q ζ ζ' r z
  few : ∀ U ∈ T, (selected A.net x ∩ U).card ≤ hitLimit s - 1

theorem Maintained.positive_round (h : Maintained A T q w)
    (hh : Hypotheses A T d o s ζ ζ' q) (hs : RoundScale d o s q)
    (hn : ∀ U ∈ T, U.Nonempty) (hr : Round A.net w p)
    (u : P × X → ℝ) (r : ℕ) :
    0 < p.law.real (success (failure A T u w p q ζ ζ' r) T (writes L) s) := by
  let K := ⌊s^reachPower d o⌋₊
  have hu := hs.half.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have he := h.failure_rare hh.a1 hh.a2 hh.a4 hr hs.positive hs.limit u ζ ζ' r
  have h₀ : 0 ≤ s := by linarith only [hs.base]
  have hk : hitLimit s ≤ K := Nat.le_floor hs.log_bound.2
  have hk' : (K:ℝ) ≤ s^reachPower d o := Nat.floor_le (pow_nonneg h₀ _)
  have hb (i : P × X) :
      (K:ℝ) * resourceWeight (reads A T) (fun z =>
        p.law.real (failure A T u w p q ζ ζ' r z)) i ≤ 1/8 := by
    apply le_trans _ hs.cheap
    apply (mul_le_mul_of_nonneg_left (hh.a1.event_resource hh.a2 hh.a4 hs.base hu he i)
      (Nat.cast_nonneg K)).trans
    exact mul_le_mul_of_nonneg_right hk' (mul_nonneg (pow_nonneg h₀ _)
      (mul_nonneg (by norm_num) (price_pos _).le))
  have hd (z : Anchor P X J T) :
      0 < (reads A T z).card ∧ (reads A T z).card ≤ K :=
    ⟨Finset.card_pos.mpr ((core_pos L hn z).mono (radius_sub A.net _)),
      Nat.le_floor (hh.a1.reads_card hh.a2 hh.a4 hs.base hu z)⟩
  exact hh.a1.avoid_hits (μ := p.law) (R := reads A T) (add := writes L)
    (dest := fun i => L.slot i.1) hs.large (coord_le (V := fun _ : P × X => Bool))
    (indep_coordinates p.coin) (fun z => (he z).localEvent) (hit_measurable hh.a2)
    (writes_sub L) hk hk' hd hb (h.hit_cost hh.a2 hr)

theorem Maintained.choose_round (h : Maintained A T q w)
    (hh : Hypotheses A T d o s ζ ζ' q) (hs : RoundScale d o s q)
    (hn : ∀ U ∈ T, U.Nonempty) (u : P × X → ℝ) (r : ℕ) :
    ∃ p x, Step A T s ζ ζ' q u w r p x := by
  obtain ⟨p,hr⟩ := (h.load hs.positive.le).exists_round
  obtain ⟨x,hx,hm⟩ := p.witness (h.positive_round hh hs hn hr u r)
  obtain ⟨ha,hb⟩ := (mem_success hs.log_bound.1).mp hx
  exact ⟨p,x,hr,hm,ha,fun U hU => (Finset.card_le_card (selected_hits A
    (hh.a2 U hU).1 x)).trans (hb U hU)⟩

end Papers.Paper01.Arrays
