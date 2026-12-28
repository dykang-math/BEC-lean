module

public import Papers.Paper01.Coloring.SurvivingEdges
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

open Blocks
variable {Q : ℝ} {b : ℕ → ℝ} {p : Law (Fin ℓ → H)} {q r j : ℕ}

/-- Tests, original neighborhoods, closed neighborhoods in the padded graph,
and ordered edges inside its neighborhoods. The index stays fixed throughout. -/
abbrev Gauge (w : Watch H V) := ↥w.tests ⊕ V ⊕ H ⊕ H

def ratio (P : SimpleGraph H) [DecidableRel P.Adj] (w : Watch H V) (Q : ℝ)
    (S : Finset H) : Gauge w → ℝ
  | .inl Z => setRatio Q S Z.val
  | .inr (.inl x) => setRatio Q S (w.nbr x)
  | .inr (.inr (.inl x)) => setRatio Q S (zone P x)
  | .inr (.inr (.inr x)) => nearRatio P Q S x

def limit (w : Watch H V) (R : ℝ) : Gauge w → ℝ
  | .inl _ => 4
  | .inr (.inl _) => 4
  | .inr (.inr (.inl _)) => 1+2/R^6
  | .inr (.inr (.inr _)) => 1-1/(2*R)

def Under (P : SimpleGraph H) [DecidableRel P.Adj] (w : Watch H V) (R Q : ℝ)
    (S : Finset H) := ∀ i, ratio P w Q S i ≤ limit w R i

omit [Fintype V] in
theorem ratio_mean (h : Fair P S b Q⁻¹ p) (hq : 4 ≤ Q) (i : Gauge w) :
    p.avg (fun y => ratio P w (Q-1) (survivors S y) i) = ratio P w Q S i := by
  rcases i with Z|x|x|x
  · exact h.set_ratio hq _
  · exact h.set_ratio hq _
  · exact h.set_ratio hq _
  exact near_ratio_mean h hq _

omit [Fintype V] in
theorem ratio_change (hq : 4 ≤ Q) (hr : 1 ≤ R) (hw : (S.card:ℝ) ≤ R*Q)
    (hl : (ℓ:ℝ) ≤ R) (y : Fin ℓ → H) (i : Gauge w) :
    |ratio P w (Q-1) (survivors S y) i - ratio P w Q S i| ≤ 8*R^2/Q := by
  rcases i with Z|x|x|x
  · exact set_ratio_change hq hr hw hl y _
  · exact set_ratio_change hq hr hw hl y _
  · exact set_ratio_change hq hr hw hl y _
  exact near_change hq hw hl y _

theorem Ground.gauges (h : Ground s K P W w ℓ k R) :
    (Fintype.card (Gauge w):ℝ) ≤ (k:ℝ)^16 := by
  unfold Gauge
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_coe]
  push_cast
  have hk : (4096:ℝ) ≤ k := by exact_mod_cast h.toSizeData.scale_pairs.1
  have ho : (1:ℝ) ≤ k := by linarith
  have hb := h.budget ℓ le_rfl
  have ht : (w.tests.card:ℝ) ≤ (k:ℝ)^9 := by
    apply le_trans hb.tests
    simpa only [← pow_mul] using pow_le_pow_left₀ (by linarith [h.large] : 0 ≤ s)
      h.toSizeData.small_s 3
  have hu : (Fintype.card V:ℝ) ≤ (k:ℝ)^5 := by
    have hm := mul_le_mul h.toSizeData.small_s h.many h.colors.le
      (pow_nonneg (Nat.cast_nonneg k) 3)
    linarith only [hb.order,hm,mul_le_mul_of_nonneg_right hk
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4),pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4]
  linarith only [ht,hu,h.small_ambient,pow_le_pow_right₀ ho (by decide : 5 ≤ 9),
    pow_le_pow_right₀ ho (by decide : 10 ≤ 16),
    mul_le_mul_of_nonneg_right hk (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 9),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 9]

end Papers.Paper01.Coloring
