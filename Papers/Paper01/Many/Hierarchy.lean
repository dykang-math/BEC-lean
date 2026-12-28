module

public import Papers.Paper01.Both.BothParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

/-- In this section β denotes ψ. The sampling tolerance is separate. -/
structure Hierarchy (k : ℕ) (ε β α ξ : ℝ) : Prop extends Both.Window k ε β where
  alpha : 0 < α
  xi : 0 < ξ
  low : 100000000 * α ≤ ξ^30000
  mid : 100000000 * ξ ≤ β^100
  big : 100000000 ≤ α^10*k
  close : delta (k-1) ≤ α^4

theorem eventually_close :
    ∀ᶠ k : ℕ in atTop, delta (k-1) ≤ (decay 4 k)^4 := by
  filter_upwards [eventually_ge_atTop 3,
    Scales.separate (i := 4) (j := 5) (by decide) (by decide)
      (by norm_num : (0:ℝ) < 1/200000) zero_lt_one (↑(4:ℕ):ℝ)] with k hk hx
  have hk' : 2 ≤ k - 1 := by omega
  rw [Real.rpow_natCast,one_mul,root_fifth (by omega)] at hx
  refine le_trans ?_ hx
  rw [delta_eq_exp (by omega),Real.exp_le_exp]
  have hl := log_succ_le_twice_log hk'
  rw [Nat.sub_add_cancel (by omega)] at hl
  linarith only [hl]

theorem eventually_hierarchy :
    ∀ᶠ k : ℕ in atTop, Hierarchy k (structuralEpsilon k) (psi k) (decay 4 k) (decay 3 k) := by
  filter_upwards [Both.eventually_window, eventually_close,
    separate_nat (i := 3) (j := 4) (by decide) (by decide)
      (by norm_num : (0:ℝ) < 1/100000000) 30000,
    separate_nat (i := 2) (j := 3) (by decide) (by decide)
      (by norm_num : (0:ℝ) < 1/100000000) 100,
    large_product (i := 4) (by decide) (by decide) 10 (by norm_num : (0:ℝ) < 100000000)]
    with k hw hc ha hb hd
  rw [decay_two (le_trans (by decide) hw.count)] at hb
  exact ⟨hw,decay_pos ..,decay_pos ..,by linarith only [ha],by linarith only [hb],hd,hc⟩

theorem Hierarchy.xi_beta (h : Hierarchy k ε β α ξ) : ξ ≤ β := by
  linarith only [h.xi,h.mid,
    pow_le_of_le_one h.beta.le h.beta_one (by decide : 100 ≠ 0)]

theorem Hierarchy.xi_one (h : Hierarchy k ε β α ξ) : ξ ≤ 1 := h.xi_beta.trans h.beta_one

theorem Hierarchy.alpha_xi (h : Hierarchy k ε β α ξ) : α ≤ ξ := by
  linarith only [h.alpha,h.low,
    pow_le_of_le_one h.xi.le h.xi_one (by decide : 30000 ≠ 0)]

theorem Hierarchy.alpha_one (h : Hierarchy k ε β α ξ) : α ≤ 1 :=
  h.alpha_xi.trans h.xi_one

theorem Hierarchy.xi_small (h : Hierarchy k ε β α ξ) : ξ ≤ 1 / 100000000 :=
  h.xi_beta.trans h.tiny

theorem Hierarchy.alpha_small (h : Hierarchy k ε β α ξ) : α ≤ 1 / 100000000 :=
  h.alpha_xi.trans h.xi_small

theorem Hierarchy.room (h : Hierarchy k ε β α ξ) {d : ℝ} (hd : (k:ℝ) ≤ d) :
    100000000 ≤ α*d := by
  apply h.big.trans
  exact mul_le_mul (pow_le_of_le_one h.alpha.le h.alpha_one (by decide))
    hd (Nat.cast_nonneg _) h.alpha.le

end Papers.Paper01.Many
