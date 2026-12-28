module

public import Papers.Paper01.Coloring.FrequentColors
public import Papers.Paper01.GraphLemmaStatements
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {s γ β q L K m U : ℝ}

structure Boost (s γ β q L : ℝ) : Prop where
  par : GraphParameters s (γ/8) (γ/8) q
  base : q = (γ/8)^5
  pos : 0 < q
  le : q ≤ γ/8
  small : γ ≤ 1
  beta : β ≤ q/64
  room : 64 ≤ q*L
  low : q^(-(1000:ℝ)) = L
  slow : L ≤ Real.sqrt s

theorem inverse_room (hp : 0 < q) (hu : q ≤ 1/8) :
    64 ≤ q*(q^1000)⁻¹ := by
  have he : q^999 ≤ 1/64 := by
    apply (pow_le_pow_of_le_one hp.le (by linarith) (by decide : 2 ≤ 999)).trans
    nlinarith
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),pow_succ q 999]
  linarith only [mul_le_mul_of_nonneg_right he hp.le]

theorem Ready.boost (h : Ready s (cutoff γ) β) (hg : 0 < γ)
    (hu : γ ≤ ((Real.log s)^8)⁻¹) : Boost s γ β ((γ/8)^5) (cutoff γ) := by
  let q := (γ/8)^5
  let L := cutoff γ
  have hl : 1 ≤ Real.log s := by linarith [h.log]
  have he : γ ≤ 1 := hu.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
  have hp : 0 < q := by unfold q; positivity
  have ha : q ≤ γ/8 := (pow_le_pow_of_le_one (by positivity : 0 ≤ γ/8)
    (by linarith) (by decide : 1 ≤ 5)).trans_eq (pow_one _)
  have hr : 64 ≤ q*L := inverse_room hp (by linarith)
  have hb : β*L ≤ 1/32 := (mul_le_mul_of_nonneg_left
    (show L ≤ L^8 by simpa only [pow_one] using
      pow_le_pow_right₀ h.one (by decide : 1 ≤ 8)) h.betaPos.le).trans h.tiny
  have hd : q^(-(1000:ℝ)) = L := by
    rw [Real.rpow_neg hp.le,show (1000:ℝ) = ((1000:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rfl
  have hx : γ/8 ≤ Real.log s ^ (-(2:ℝ)) := by
    rw [Real.rpow_neg (by linarith),Real.rpow_two]
    apply le_trans (b := γ) (by linarith)
    exact hu.trans (inv_anti₀ (pow_pos (by linarith : 0 < Real.log s) 2)
      (pow_le_pow_right₀ hl (by decide : 2 ≤ 8)))
  refine ⟨⟨by positivity,hx,by positivity,hx,by rw [min_self],?_⟩,rfl,hp,ha,he,?_,hr,hd,?_⟩
  · have hz : L ≤ s := by have := h.slow; change cutoff γ ≤ s; linarith [h.pos]
    apply (Real.rpow_le_rpow_of_nonpos h.pos hz (by norm_num : -(1:ℝ)/1000 ≤ 0)).trans
    rw [← show q^(-(1000:ℝ)) = cutoff γ from hd,← Real.rpow_mul hp.le,
      show -(1000:ℝ)*(-1/1000) = 1 by norm_num,Real.rpow_one]
  · apply le_of_mul_le_mul_right _ h.pos
    change β*L ≤ q/64*L
    linarith only [hb,hr]
  apply (Real.le_sqrt (by exact h.pos.le) (by linarith [h.large])).mpr
  exact (pow_le_pow_right₀ h.one (by decide : 2 ≤ 7)).trans h.slow7

end Papers.Paper01.Coloring
