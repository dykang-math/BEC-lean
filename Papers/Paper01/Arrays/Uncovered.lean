module

public import Papers.Paper01.Arrays.FinalMargin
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


variable {Y : Type*} [Fintype Y] {z : ℝ}

omit [Fintype X] in
theorem Slices.exact_count (B : Slices L Y) (hm : matching L M)
    (hs : S ⊆ entries L) :
    projected Finset.univ B.fiber (B.coeff S) (past M) +
      uncoveredMass L B.fiber M S = entryMass L S := by
  rw [← B.coeff_sum hs,projected,uncoveredMass,vacant,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_past]
  split
  next he => rw [he,Finset.card_empty,Nat.cast_zero,mul_zero,zero_add]; rfl
  next he =>
    have hc := Nat.le_antisymm (show (M ∩ B.fiber y).card ≤ 1 from hm (B.tag y))
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    rw [hc,Nat.cast_one,mul_one,add_zero]

omit [Fintype X] in
theorem Setting.forecast_line (g : Setting A T d o s ζ ζ' q τ) (hz : q ≤ z)
    (hf : entryMass L (A.forbidden ∩ line L l) ≤ z/2) :
    1-4*z ≤ ∑ i ∈ line L l, forecast 0 (initial A q) τ i := by
  have hq := g.scale.positive.le
  have he := initial_exact A q ((line_square L l).trans (square_subset L _))
  rw [line_mass] at he
  have hu := (initial_total A g.scale.half (line L l))
  rw [line_mass] at hu
  have hm := mass_nonneg L (A.forbidden ∩ line L l)
  have hv := Finset.sum_nonneg (s := line L l) (fun i _ => initial_nonneg A g.scale.half i)
  simp only [forecast,Pi.zero_apply,zero_add,← Finset.mul_sum]
  have hb := mul_le_mul g.duration.endBound (hu.trans (show (1-2*q)*1 ≤ 1 by linarith only [hq])) hv hq
  linarith only [hb,hz,hq,hf,he,mul_nonneg hq hm]

theorem Run.uncovered (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hs : S ∈ T) (B : Slices L Y)
    (hb : ∀ u w p r, projectedBad B A u w p q r S ⊆ testBad A u w p q r S)
    (hz : q ≤ z) (hf : ∀ y, entryMass L (A.forbidden ∩ B.fiber y) ≤ z/2) :
    uncoveredMass L B.fiber M S ≤ 50*z := by
  have hm := (h.balance g le_rfl).choice.matching
  have ht := g.a2 S hs
  have hx := B.exact_count hm ht.1
  have hy := h.project g hs B hb
  have ha := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (g.forecast_line (l := B.tag y) hz (hf y)) (B.coeff_nonneg S y)
  rw [← Finset.sum_mul,B.coeff_sum ht.1] at ha
  have hu := mul_le_mul_of_nonneg_left ht.2.1 (g.scale.positive.le.trans hz)
  unfold projected at hx hy
  unfold Slices.fiber at hx hy ⊢
  linarith only [hx,hy,ha,hu,hz,g.duration.error,g.scale.positive]

end Papers.Paper01.Arrays
