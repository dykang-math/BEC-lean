module

public import Papers.Paper01.Arrays.FinalMargin
public import Papers.Paper01.Arrays.RetainScale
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

variable {n τ : ℕ} {x : P × X → Bool} {M N : Finset (P × X)}

variable [Fintype X]


variable {j : J}

omit [Fintype X] in
theorem Setting.center_weight (g : Setting A T d o s ζ ζ' q τ) (j : J) :
    (ζ * ζ' / 16 - q/2) * size L j / 2 ≤
      ∑ i ∈ center A ζ ζ' j, initial A q i := by
  have hs := center_subset_square A ζ ζ' j
  have hm := size_pos L j
  have hz := g.parameters.1.le
  have hz' := g.parameters.2.2.1.le
  obtain ⟨hc,hr⟩ := g.a5.good_lines hz hz' j
  have he : ζ*ζ'/16 * size L j ≤ entryMass L (center A ζ ζ' j) := by
    rw [mass_of_subset L hs, le_div_iff₀ hm, center, Finset.card_product, Nat.cast_mul]
    apply le_trans _ (mul_le_mul hc hr (by positivity) (Nat.cast_nonneg _))
    exact le_of_eq (by ring)
  have hf := (mass_mono L (Finset.inter_subset_inter
    (Finset.Subset.refl A.forbidden) hs)).trans (g.a3.forbidden_mass g.parameters j)
  have hb : 1/2 ≤ 1-2*q := by
    have hq : q ≤ 1/16 := g.scale.limit.trans ((min_le_left ..).trans (by norm_num))
    linarith only [hq]
  rw [initial_exact A q (hs.trans (square_subset L _))]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb
    (sub_nonneg.mpr (mass_mono L Finset.inter_subset_right)))
  linarith only [he,hf]

theorem Run.middle_count (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hζ : RetainScale ζ ζ' q) (j : J) :
    θ^2/32 * ζ * ζ' * size L j ≤ ((A.middle M ζ ζ' j).card : ℝ) := by
  have hm := size_pos L j
  have hw := g.center_weight j
  have he := h.middle g.duration.pos j
  have hh := mul_le_mul_of_nonneg_left hw theta_pos.le
  have ha := mul_le_mul_of_nonneg_right hζ.middle hm.le
  have hb := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one g.scale.positive.le (g.scale.half.trans (by norm_num : (1:ℝ)/2 ≤ 1))
      (by decide : (2:ℕ) ≠ 0)) hm.le
  have hu := mul_le_mul_of_nonneg_left he hm.le
  rw [mul_sub,← mul_assoc, mul_one_div_cancel hm.ne',one_mul,← mul_assoc (size L j : ℝ) (1 / _),
    mul_one_div_cancel hm.ne',one_mul] at hu
  unfold θ at hh hu ⊢
  linarith only [hh,ha,hb,hu,mul_pos g.scale.positive hm]

end Papers.Paper01.Arrays
