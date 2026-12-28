module

public import Papers.Paper01.Both.BothParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

/-- The precise form of the one-side estimate for the two totals,
with a freely adjustable error coefficient. -/
theorem small_totals (h : FullQuota f γ a) (hs : Scale ε γ) (hb : 0 < b)
    (ht : 342 * β ≤ b * γ) (hw : 8 / b ≤ β^7 * width G)
    (hd : averageDeficit G ≤ 3 * β^8) :
    (Fintype.card f.Node:ℝ) + ∑ i, (f.shortfall i:ℝ) ≤ b * β^7 * Fintype.card V := by
  have hn : 0 ≤ (Fintype.card V:ℝ) := Nat.cast_nonneg _
  have hu := h.center_count hs
  have hy := (div_le_iff₀ hb).mp hw
  have hx := mul_le_mul_of_nonneg_right hy hn
  have hz : 2 * (f.Z.card:ℝ) ≤ b * β^7 * Fintype.card V / 2 := by
    apply le_of_mul_le_mul_right _ (width_pos G)
    linarith only [hx,hu]
  have hd' : 57 * (averageDeficit G * Fintype.card V / γ) ≤
      b * β^7 * Fintype.card V / 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hs.gamma]
    have hβ : 0 ≤ β^7 := by
      by_contra! hneg
      exact (mul_neg_of_neg_of_pos hneg (width_pos G)).not_ge ((by positivity : 0 ≤ 8/b).trans hw)
    linarith only [mul_le_mul_of_nonneg_right hd hn,
      mul_le_mul_of_nonneg_right ht (mul_nonneg hβ hn)]
  exact (h.local_total hs).trans ((add_le_add hd' hz).trans_eq (by ring))

/-- Both summands are nonnegative and have a common budget. -/
structure Selected (f : Frame G ε) (β : ℝ) : Prop extends FullQuota f (ε^100) (spread ε) where
  budget : (Fintype.card f.Node:ℝ) + ∑ i, (f.shortfall i:ℝ) ≤ errorRate β * Fintype.card V

theorem Selected.nodes (h : Selected f β) : (Fintype.card f.Node:ℝ) ≤
    errorRate β * Fintype.card V :=
  (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))).trans h.budget

theorem Selected.gaps (h : Selected f β) : (∑ i, (f.shortfall i:ℝ)) ≤
    errorRate β * Fintype.card V :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h.budget

theorem Window.select (h : Window k ε β) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : k ≤ D G) (hd : averageDeficit G ≤ 3*β^8) : ∃ f : Frame G ε, Selected f β := by
  have hw : (k:ℝ) ≤ width G := Nat.cast_le.mpr hk
  obtain ⟨Z,hZ⟩ := h.scale.decompose G
  obtain ⟨f,_,hf⟩ := hZ.full_quota h.scale (h.wide hw) le_rfl h.spread
  refine ⟨f,hf,?_⟩
  have ht : 342*β ≤ 1/10000 * ε^100 := by linarith only [h.fast,h.beta]
  have hb : 8/(1/10000:ℝ) ≤ β^7 * width G := by
    linarith only [h.large,mul_le_mul_of_nonneg_left hw (pow_nonneg h.beta.le 7)]
  have hh := small_totals hf h.scale (by norm_num : (0:ℝ) < 1/10000) ht hb hd
  unfold errorRate
  exact hh.trans_eq (by ring)

theorem eventually_small_totals {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    k ≤ D G → averageDeficit G ≤ 3*psi k^8 →
    ∀ (f : Frame G (structuralEpsilon k)) (a : ℝ),
      FullQuota f (structuralEpsilon k^100) a →
      (Fintype.card f.Node:ℝ) + ∑ i, (f.shortfall i:ℝ) ≤ b * psi k^7 * Fintype.card V := by
  filter_upwards [eventually_window,separate_nat (i := 1) (j := 2) le_rfl
    (by decide) (by positivity : 0 < b/342) 100,large_product (i := 2) (by decide)
    (by decide) 7 (by positivity : 0 < 8/b)] with k hw ht hl
  intro V _ G _ hk hd f a hf
  have hk' : 1 ≤ k := (by decide : 1 ≤ 64).trans hw.count
  rw [decay_two hk',decay_one] at ht
  rw [decay_two hk'] at hl
  exact small_totals hf hw.scale hb (by linarith only [ht])
    (hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
      (pow_nonneg (psi_pos _).le 7))) hd

end Papers.Paper01.Both
