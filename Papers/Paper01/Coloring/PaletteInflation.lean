module

public import Papers.Paper01.Coloring.PaletteSeparation
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {s γ β L R K k a d : ℝ}

theorem inflated_degree (hk : 0 ≤ K) (hm : K ≤ 3/2*k) (hr : 0 < R)
    (hh : (K-k)*R^6 ≤ K/4) (hb : β*R^6 ≤ 1/64) :
    (1+β)*K ≤ (1+(R^6)⁻¹)*k := by
  have ht : ((1+β)*K-k)*R^6 ≤ k := by
    linarith only [mul_le_mul_of_nonneg_right hb hk,hh,hm,hk]
  rw [add_mul _ _ k,one_mul,← sub_le_iff_le_add',le_inv_mul_iff₀ (by positivity)]
  rwa [mul_comm]

theorem inflated_edges (hk : 0 ≤ K) (hr : 64 ≤ R)
    (hg : γ ≤ 1) (hh : 2 ≤ γ*R) (hb : K ≤ (1+(R^6)⁻¹)*k) :
    (1-γ)*K^2 ≤ (1-R⁻¹)*k^2 := by
  have ha : 0 < R := by linarith
  have ht : 3*(R^6)⁻¹ ≤ R⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) ha,one_mul]
    have hh' := pow_le_pow_right₀ (show 1 ≤ R by linarith) (by decide : 2 ≤ 6)
    nlinarith only [hh',hr]
  have he : (1+(R^6)⁻¹)^2 ≤ 1+R⁻¹ := by
    have hu : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hx : 0 ≤ (R^6)⁻¹ := by positivity
    nlinarith only [ht,hu,hx]
  have hx : 2*R⁻¹ ≤ γ := by rwa [← div_eq_mul_inv,div_le_iff₀ ha]
  have h1 : (1-γ)*(1+(R^6)⁻¹)^2 ≤ 1-R⁻¹ := by
    apply (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hg)).trans
    have hg' : 0 < γ := pos_of_mul_pos_left (show 0 < γ*R by linarith) ha.le
    linarith only [hx,mul_nonneg hg'.le (inv_nonneg.mpr ha.le)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hb 2) (sub_nonneg.mpr hg)).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem Vast.choice (h : Vast s γ L β) (hp : 0 ≤ K) (hm : K ≤ 3/2*k)
    (hn : k ≤ K)
    (ht : K-k ≤ 2*(K/L^7)) (hx : 0 < d → K-k ≤ β*K)
    (ha : K/L^7 ≤ k-d) :
    ∃ R, 4*L ≤ R ∧ R ≤ L^7 ∧ (K-k)*R^6 ≤ K/4 ∧ d ≤ (1-R⁻¹)*k := by
  by_cases he : 0 < d
  · have hl := h.pos
    refine ⟨L^7,h.scale,le_rfl,?_,?_⟩
    · apply (mul_le_mul_of_nonneg_right (hx he) (by positivity : 0 ≤ (L^7)^6)).trans
      linarith only [mul_le_mul_of_nonneg_right
        (h.beta_cost le_rfl (pow_nonneg hl.le 7)) hp,hp]
    rw [div_eq_inv_mul] at ha
    linarith only [ha,mul_le_mul_of_nonneg_left hn (show 0 ≤ (L^7)⁻¹ by positivity)]
  refine ⟨4*L,le_rfl,h.scale,(mul_le_mul_of_nonneg_right ht
    (Even.pow_nonneg (by decide) _)).trans (h.loss hp),?_⟩
  have hh : (4*L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.one])
  exact (le_of_not_gt he).trans (mul_nonneg (sub_nonneg.mpr hh) (by linarith))

end Papers.Paper01.Coloring
