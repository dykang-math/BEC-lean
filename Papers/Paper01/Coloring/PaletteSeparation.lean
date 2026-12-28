module

public import Papers.Paper01.Coloring.PadPalette
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Filter

variable {s γ β L R K k : ℝ}

/-- Explicit scale conditions, uniform over all graphs and color sizes. -/
structure Vast (s γ L β : ℝ) : Prop extends Room s γ L β where
  huge : 65536 ≤ L
  separation : L^28002 ≤ s
  smallLoss : β*L^42 ≤ 1/64

theorem Regime.vast {α : Type*} {l : Filter α} {f g b : α → ℝ} (h : Regime l f g b) :
    ∀ᶠ i in l, Vast (f i) (g i) (cutoff (g i)) (b i) := by
  filter_upwards [h.ready,h.gamma,h.upper,h.diverges.eventually (eventually_ge_atTop 65536),
    h.slow 28002 (by decide),h.tiny 42 (by decide) (by norm_num : (0:ℝ) < 1/64)]
    with i hr hg hu hx hs hb
  exact ⟨hr.room_of_boost (hr.boost hg hu),hx,hs,hb⟩

theorem Vast.scale (h : Vast s γ L β) : 4*L ≤ L^7 := by
  have hp : 4 ≤ L^6 := (show 4 ≤ L by linarith [h.huge]).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ h.one (by decide : 1 ≤ 6))
  rw [pow_succ L 6]
  exact mul_le_mul_of_nonneg_right hp h.pos.le

theorem Vast.many (h : Vast s γ L β) (hr : R ≤ L^7) (hp : 0 ≤ R)
    (hs : Real.sqrt s ≤ K) (hk : K ≤ 3/2*k) : R^2000 ≤ k := by
  have ht : L^14001 ≤ Real.sqrt s := by
    apply (Real.le_sqrt (pow_nonneg h.pos.le _) (by linarith [h.large])).mpr
    rw [← pow_mul]
    exact h.separation
  have ha := pow_le_pow_left₀ hp hr 2000
  rw [← pow_mul] at ha
  have hh := mul_le_mul_of_nonneg_left (show 2 ≤ L from h.largeL)
    (pow_nonneg h.pos.le 14000)
  have hh' : L^14000 * 2 ≤ L^14001 :=
    hh.trans_eq (pow_succ L 14000).symm
  have hn : 0 ≤ R^2000 := pow_nonneg hp _
  have he : 2*R^2000 ≤ K := by
    apply le_trans _ (hh'.trans (ht.trans hs))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ha (by norm_num)
  linarith only [he,hk,hn]

theorem Vast.loss (h : Vast s γ L β) (hk : 0 ≤ K) :
    (2*(K/L^7))*(4*L)^6 ≤ K/4 := by
  have hp := h.pos
  rw [mul_assoc,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_pow, pow_succ L 6]
  linarith only [mul_le_mul_of_nonneg_left h.huge (show 0 ≤ K*L^6 by positivity),
    mul_nonneg hk (pow_nonneg hp.le 6)]

theorem Vast.beta_cost (h : Vast s γ L β) (hr : R ≤ L^7) (hp : 0 ≤ R) :
    β*R^6 ≤ 1/64 := by
  apply le_trans _ h.smallLoss
  rw [show L^42 = (L^7)^6 by rw [← pow_mul]]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hr 6) h.betaPos.le

end Papers.Paper01.Coloring
