module

public import Papers.Paper01.TableRegimes
public import Papers.Paper01.Parts.TotalDeficits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

def errorRate (β : ℝ) := β^7 / 10000
def spread (ε : ℝ) := 16 * ε^100 / ε

/-- A common numerical range, independent of either graph. -/
structure Window (k : ℕ) (ε β : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1 / 128
  beta : 0 < β
  fast : 100000000 * β ≤ ε^100
  large : 100000000 ≤ β^7 * k
  slack : delta (k-1) ≤ β^8
  count : 64 ≤ k

theorem eventually_window : ∀ᶠ k : ℕ in atTop, Window k (structuralEpsilon k) (psi k) := by
  obtain ⟨D₀,_,hD⟩ := exists_parameter_threshold
  filter_upwards [eventually_ge_atTop 64,eventually_ge_atTop (D₀+1),
    epsilon_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/128),
    separate_nat (i := 1) (j := 2) le_rfl (by decide)
      (by norm_num : (0:ℝ) < 1/100000000) 100,
    large_product (i := 2) (by decide) (by decide) 7 (by norm_num : (0:ℝ) < 100000000)]
    with k hk hd he hf hl
  have hk' : 1 ≤ k := by omega
  rw [decay_two hk',decay_one] at hf
  rw [decay_two hk'] at hl
  refine ⟨structuralEpsilon_pos _,he,psi_pos _,by linarith only [hf],hl,?_,hk⟩
  have hs := (hD (k-1) (by omega)).2
  rwa [Nat.sub_add_cancel hk'] at hs

theorem Window.one (h : Window k ε β) : ε ≤ 1 := h.small.trans (by norm_num)

theorem Window.tiny (h : Window k ε β) : β ≤ 1/100000000 := by
  linarith only [h.fast,pow_le_one₀ h.pos.le h.one (n := 100)]

theorem Window.beta_one (h : Window k ε β) : β ≤ 1 := h.tiny.trans (by norm_num)

theorem Window.rate_pos (h : Window k ε β) : 0 < errorRate β :=
  div_pos (pow_pos h.beta _) (by norm_num)

theorem Window.rate_small (h : Window k ε β) : errorRate β ≤ β/10000 :=
  div_le_div_of_nonneg_right (pow_le_of_le_one h.beta.le h.beta_one (by decide)) (by norm_num)

theorem Window.slack_le (h : Window k ε β) : delta (k-1) ≤ errorRate β := by
  have hh := mul_le_mul_of_nonneg_left h.tiny (pow_nonneg h.beta.le 7)
  apply h.slack.trans
  rw [pow_succ,errorRate]
  linarith only [hh,pow_nonneg h.beta.le 7]

theorem Window.sized (h : Window k ε β) {d : ℝ} (hd : k ≤ d) :
    10000 ≤ errorRate β * d := by
  unfold errorRate
  linarith only [h.large,mul_le_mul_of_nonneg_left hd (pow_nonneg h.beta.le 7)]

theorem Window.gamma (h : Window k ε β) : 0 < ε^100 := pow_pos h.pos _

theorem Window.scale (h : Window k ε β) : Scale ε (ε^100) :=
  scale_of_pow h.pos (h.small.trans (by norm_num)) h.gamma le_rfl

theorem Window.wide (h : Window k ε β) {d : ℝ} (hd : k ≤ d) : 1 ≤ ε^100*d := by
  have h₀ := h.sized hd
  have hd' := (Nat.cast_nonneg _).trans hd
  linarith only [h₀,mul_le_mul_of_nonneg_right h.fast hd',
    mul_le_mul_of_nonneg_right h.rate_small hd']

theorem Window.spread (h : Window k ε β) : Both.spread ε ≤ ε^60 := by
  rw [Both.spread,div_le_iff₀ h.pos,← pow_succ, show 60 + 1 = 61 by decide,show 100 = 61 + 39 by decide,pow_add]
  have hh := (pow_le_of_le_one h.pos.le h.one (by decide : 39 ≠ 0)).trans h.small
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h.pos.le 61),pow_nonneg h.pos.le 61]

end Papers.Paper01.Both
