module

public import Papers.Paper01.Many.UnitAverage
public import Papers.Shared.Probability.SubsetScale
public import Papers.Shared.GraphTheory.SampleSupports
public import Papers.Paper01.TableRegimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Papers.Shared.PermutationStats

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

/-- The tolerance called beta in the sampling argument, distinct from psi. -/
def tolerance (k : ℕ) := Real.exp (-(1/10:ℝ)*root k^5)

theorem column_regime :
    Coloring.Regime atTop (fun k : ℕ => (k:ℝ)) (fun k => (decay 4 k)^2 / 4)
      (fun k => 2*tolerance k) :=
  palette_regime (j := 5) (by decide) (by decide) (by decide) (by decide)
    (by norm_num : (0:ℝ) < 1/10) (fun k => mul_pos (by norm_num) (Real.exp_pos _))
    (Eventually.of_forall fun _ => le_rfl)

/-- The sampling scale must work for every graph width at least k. -/
structure Accuracy (k : ℕ) (α ξ ζ : ℝ) : Prop where
  pos : 0 < ζ
  small : 8*ζ ≤ α^2
  choose : ∀ d : ℝ, (k:ℝ) ≤ d → ∃ η, SampleRange d η ∧ 8*η ≤ ζ*ξ^60

theorem eventually_accurate :
    ∀ᶠ k : ℕ in atTop, Accuracy k (decay 4 k) (decay 3 k) (tolerance k) := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp eventually_sample_range
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop w),
    Scales.separate (i := 4) (j := 5) (by decide) (by decide)
      (by norm_num : (0:ℝ) < 1/10) (by norm_num : (0:ℝ) < 1/8) ((2:ℕ):ℝ),
    Scales.separate (i := 3) (j := 5) (by decide) (by decide)
      (by norm_num : (0:ℝ) < 1/40) (by norm_num : (0:ℝ) < 1/4) ((60:ℕ):ℝ)]
    with k hk hw' ht he
  rw [Real.rpow_natCast] at ht he
  refine ⟨Real.exp_pos _,?_,?_⟩
  · unfold tolerance
    linarith only [ht]
  intro d hd
  refine ⟨_,hw d (hw'.trans hd),?_⟩
  have hn : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hy := Real.rpow_le_rpow hn.le hd (by norm_num : (0:ℝ) ≤ 1/8)
  have hp := Real.rpow_pos_of_pos hn (1/8:ℝ)
  have hx : 8*(1/(2*d^((1:ℝ)/8))) ≤ 4*(k:ℝ)^(-(1/8:ℝ)) := by
    rw [Real.rpow_neg hn.le,← div_eq_mul_inv,← mul_div_assoc,
      div_le_div_iff₀ (mul_pos (by norm_num) (hp.trans_le hy)) hp]
    linarith only [hy]
  apply hx.trans
  rw [nat_rpow hk,show -(1/8:ℝ)*root k^5 = -(1/10:ℝ)*root k^5 + -(1/40:ℝ)*root k^5 by ring,
    Real.exp_add,tolerance]
  linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(1/10:ℝ)*root k^5)).le]

end Papers.Paper01.Many
