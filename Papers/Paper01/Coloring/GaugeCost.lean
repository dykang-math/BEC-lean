module

public import Papers.Paper01.Coloring.DrawOnPool
public import Papers.Shared.Probability.MeanExponential
import Mathlib.Tactic.FieldSimp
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
variable {Q : ℝ} {b : ℕ → ℝ} {μ : Law (Fin ℓ → H)} {p q r j : ℕ}

  {u : V → ℕ}

/-- This extra scale separation is obtained from the choice R ≤ L^7. -/
theorem charge_small (hr : 64 ≤ R) (hs : R^16 ≤ s) :
    (s^12)⁻¹ ≤ ((R^96)⁻¹)^2 ∧ (R^96)⁻¹ ≤ 1 := by
  have hp : 0 < R := by linarith
  refine ⟨?_,inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  rw [inv_pow,← pow_mul]
  apply inv_anti₀ (by positivity)
  have hh := pow_le_pow_left₀ (pow_nonneg hp.le 16) hs 12
  rw [← pow_mul] at hh
  exact hh

theorem Quotas.rescale (h : Quotas k p r R) (hq : (r:ℝ) ≤ Q) :
    (k:ℝ)/R^120 * (8*R^2/Q) ≤ (R^96)⁻¹ := by
  have hr := h.large
  have hp : 0 < R := by linarith
  have ht : 0 < Q := (by positivity : 0 < R^10).trans_le (h.last.trans hq)
  have hk : (k:ℝ) ≤ 4*R^20*Q := by
    linarith only [h.pl,mul_le_mul_of_nonneg_left h.rl (by positivity : 0 ≤ R^10),
      mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ R^20)]
  have hh : 32 ≤ R^2 := by nlinarith
  have he : 4*R^20*Q*8 ≤ R^22*Q := by
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ R^20*Q)]
  field_simp
  linarith only [hk,he]

def cost (P : SimpleGraph H) [DecidableRel P.Adj] (w : Watch H V)
    (R : ℝ) (k : ℕ) (Q : ℝ) (j : ℕ) (S : Finset H) :=
  potential (((R^96)⁻¹)^2) j
    (fun i => ((k:ℝ)/R^120)*(ratio P w Q S i - limit w R i))

theorem cost_under (hr : 64 ≤ R) (hk : 0 < (k:ℝ)) (h : cost P w R k Q j S < 1) :
    Under P w R Q S := by
  have hp : 0 < R := by linarith
  intro i
  have he := score_negative (sq_nonneg (R^96)⁻¹) h i
  exact (sub_neg.mp (neg_of_mul_neg_right he (by positivity : 0 ≤ (k:ℝ)/R^120))).le

theorem Ground.cost_step (h : Ground s K P W w ℓ k R)
    (hu : R^16 ≤ s) (hc : Quotas k p r R)
    (hr : (r:ℝ) ≤ Q) (hn : (S.card:ℝ) = ℓ*Q) (hf : Fair P S b Q⁻¹ μ) :
    μ.avg (fun y => cost P w R k (Q-1) j (survivors S y)) ≤
      (1-(s^12)⁻¹)*cost P w R k Q (j+1) S := by
  obtain ⟨he,hb⟩ := charge_small h.largeR hu
  have hs : 0 < s := by linarith [h.large]
  have hp : 0 < R := by linarith [h.largeR]
  have hq := (quota_large h.largeR (hc.last.trans hr)).1
  have hw : (S.card:ℝ) ≤ R*Q :=
    hn.trans_le (mul_le_mul_of_nonneg_right h.length (by linarith))
  apply Law.centered_potential (x := ratio P w Q S)
    (y := fun y => ratio P w (Q-1) (survivors S y)) (z := limit w R)
    (by positivity) (tolerance h.large) he hb (fun i => ratio_mean hf hq i)
  intro i y
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/R^120)]
  exact (mul_le_mul_of_nonneg_left
    (ratio_change hq (by linarith [h.largeR]) hw h.length y i) (by positivity)).trans (hc.rescale hr)

end Papers.Paper01.Coloring
