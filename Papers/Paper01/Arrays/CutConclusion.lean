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


variable {z : ℝ} {j : J}

theorem Run.line_count (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ)
    (hz : q ≤ z^5 ∧ z^5 ≤ θ^2/16 * z)
    (hf : entryMass L (A.forbidden ∩ line L l) ≤ z^5/2)
    (hg : z * size L (lineIndex L l) / 2 ≤ ∑ e ∈ line L l, (1-A.gain e)) :
    θ^2/32 * z * size L (lineIndex L l) ≤ ((A.available M ∩ line L l).card : ℝ) := by
  have hs := line_square L l
  have hm := size_pos L (lineIndex L l)
  have hb := h.available g (hs.trans (square_subset L _)) (lineIndex L l)
    (by norm_num : (0:ℝ) < 1) (fun _ _ _ _ => ⟨.inl l,fun _ hv => Or.inr hv⟩)
  rw [mass_of_subset L (Finset.inter_subset_right.trans hs)] at hf
  have hh := (div_le_iff₀ hm).mp hf
  have hp := mul_le_mul_of_nonneg_left hg (show 0 ≤ θ^2/4 by positivity)
  have hq := mul_le_mul_of_nonneg_right hz.1 hm.le
  have hc := mul_le_mul_of_nonneg_right hz.2 hm.le
  linarith only [hb,hh,hp,hq,hc,mul_pos g.scale.positive hm]

theorem Run.rectangle_count (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ)
    {U : Finset X} {V : Finset P} (hu : U ⊆ rowsAt L j) (hv : V ⊆ slots L j)
    (hg : ∀ p ∈ V, ∀ x ∈ U, z/4 ≤ 1-A.gain (p,x)) :
    θ^2/16 * z * U.card * V.card - 50*q*(size L j : ℝ)^2 ≤
      ((A.available M ∩ (V ×ˢ U)).card : ℝ) := by
  have hs : V ×ˢ U ⊆ square L j := Finset.product_subset_product hv hu
  have ht : (V,U) ∈ cuts L j :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hv,Finset.mem_powerset.mpr hu⟩
  have hb := h.available g (hs.trans (square_subset L _)) j (size_pos L j)
    (fun _ _ _ _ => ⟨.inr (.inr j),fun _ he =>
      Or.inr (Set.mem_iUnion₂.mpr ⟨(V,U),ht,he⟩)⟩)
  have hf : ((A.forbidden ∩ (V ×ˢ U)).card : ℝ) ≤ q/2 * (size L j : ℝ)^2 :=
    (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) hs))).trans
      (g.a3.forbidden_count g.parameters j)
  have ha : ∑ _ ∈ V ×ˢ U, z/4 ≤ ∑ e ∈ V ×ˢ U, (1-A.gain e) := by
    refine Finset.sum_le_sum fun ⟨p,x⟩ he => ?_
    obtain ⟨hp,hx⟩ := Finset.mem_product.mp he
    exact hg p hp x hx
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul] at ha
  have hp := mul_le_mul_of_nonneg_left ha (show 0 ≤ θ^2/4 by positivity)
  linarith only [hp,hb,hf,mul_nonneg g.scale.positive.le (sq_nonneg (size L j : ℝ))]

end Papers.Paper01.Arrays
