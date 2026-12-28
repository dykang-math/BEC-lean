module

public import Papers.Paper01.Both.BaseSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


def peak (f : Frame G ε) (g : Frame F ε) : ℝ :=
  max (Fintype.card f.Node:ℝ) (Fintype.card g.Node:ℝ)

/-- Use the same larger total on both sides. -/
def Active (β : ℝ) (f : Frame G ε) (g : Frame F ε) (i : ↥f.Z) : Prop :=
  β^3 * Fintype.card ↥f.Z * (f.heavyAt i.val).card ≤ peak f g

def excluded (β : ℝ) (f : Frame G ε) (g : Frame F ε) : Finset ↥f.Z :=
  Finset.univ.filter (fun i => ¬ Active β f g i)

theorem Window.slow (h : Window k ε β) : 4 * β * Parts.rate ε ≤ 1 := by
  rw [Parts.rate, ← div_eq_mul_inv,div_le_iff₀ (pow_pos h.pos 15)]
  linarith only [h.fast,h.beta,
    pow_le_pow_of_le_one h.pos.le h.one (by decide : 15 ≤ 100)]

theorem Window.slower (h : Window k ε β) : 4 * β^3 * Parts.rate ε ≤ 1 :=
  le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one h.beta.le h.beta_one (by decide : 3 ≠ 0))
      (by norm_num : (0:ℝ) ≤ 4)) (inv_nonneg.mpr (pow_pos h.pos 15).le)) h.slow

theorem Board.excluded_gap (h : Board k n ε β f g) (i : ↥f.Z) (hi : ¬ Active β f g i) :
    baseSize n f g ≤ (f.shortfall i:ℝ) := by
  apply le_of_mul_le_mul_left _ h.count_pos
  have hb : (Fintype.card g.Node:ℝ) ≤ peak f g := le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left (h.first.heavy h.range.scale i)
    (mul_nonneg (pow_pos h.range.beta 3).le h.count_pos.le)
  have he := mul_le_mul_of_nonneg_right h.range.slower
    (mul_nonneg h.count_pos.le (Nat.cast_nonneg (α := ℝ) (f.shortfall i)))
  linarith only [hb,h.base_limit,he,hm,lt_of_not_ge hi]

theorem Board.heavy_total (h : Board k n ε β f g) :
    ∑ i : ↥f.Z, ((f.heavyAt i.val).card : ℝ) ≤ 2 * Parts.rate ε * peak f g := by
  rw [Finset.sum_coe_sort f.Z (fun z => ((f.heavyAt z).card:ℝ))]
  exact (h.first.heavy_sum h.range.scale).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_pos h.range.pos 15).le)))

theorem few_heavy {I : Type*} [Fintype I] (t : I → ℝ) (E : Finset I)
    {u l : ℝ} (hb : 0 < β) (hp : 0 ≤ u) (hh : 4 * β * l ≤ 1)
    (hE : ∀ i ∈ E, u < β^3 * Fintype.card I * t i)
    (hs : ∑ i ∈ E, t i ≤ 2*l*u) :
    (E.card:ℝ) ≤ β^2 * Fintype.card I := by
  have hx := mul_nonneg (sq_nonneg β) (Nat.cast_nonneg (Fintype.card I))
  by_contra! hlt
  have hj := Finset.card_pos.mp (Nat.cast_pos.mp (hx.trans_lt hlt))
  have hg := Finset.sum_lt_sum_of_nonempty hj (f := fun _ => u)
    (g := fun i => β^3 * Fintype.card I * t i) hE
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hg
  have ht := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (pow_pos hb 3).le (Nat.cast_nonneg (Fintype.card I)))
  linarith only [hg,ht,mul_nonneg hx hp,mul_le_mul_of_nonneg_right hlt.le hp,
    mul_le_mul_of_nonneg_right hh (mul_nonneg hx hp)]

theorem Board.excluded_count (h : Board k n ε β f g) :
    ((excluded β f g).card:ℝ) ≤ β^2 * Fintype.card ↥f.Z := by
  apply few_heavy (fun i : ↥f.Z => ((f.heavyAt i.val).card:ℝ)) _ h.range.beta
    (show 0 ≤ peak f g from (Nat.cast_nonneg _).trans (le_max_left _ _)) h.range.slow
  · exact fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Nat.cast_nonneg _)) h.heavy_total

end Papers.Paper01.Both
