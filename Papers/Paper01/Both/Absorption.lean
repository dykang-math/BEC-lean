module

public import Papers.Paper01.Both.ActiveParts
public import Papers.Shared.Probability.TopWeight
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


def reduction (n : ℕ) (f : Frame G ε) (g : Frame F ε) (i : ↥f.Z) :=
  min (baseSize n f g) (f.shortfall i:ℝ)

def weight (n : ℕ) (f : Frame G ε) (g : Frame F ε) (i : ↥f.Z) :=
  max (baseSize n f g) (f.shortfall i:ℝ) / width G

theorem Board.reduction_nonneg (h : Board k n ε β f g) (i : ↥f.Z) :
    0 ≤ reduction n f g i := le_min h.base_nonneg (Nat.cast_nonneg _)

theorem Board.weight_bounds (h : Board k n ε β f g) (i : ↥f.Z) :
    0 ≤ weight n f g i ∧ weight n f g i ≤ 1 := by
  have hu : width G / 16 ≤ width G := by linarith only [width_pos G]
  exact ⟨div_nonneg ((Nat.cast_nonneg _).trans (le_max_right _ _)) (width_pos G).le,
    div_le_one_of_le₀ (max_le ((h.size_small h.base_limit).trans hu)
      ((h.gap_small i).trans hu)) (width_pos G).le⟩

theorem Board.weighted_sum (h : Board k n ε β f g) :
    ∑ i, weight n f g i * reduction n f g i =
      Fintype.card ↥f.Z * baseSize n f g - Fintype.card g.Node := by
  rw [h.base_total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight,reduction,div_mul_eq_mul_div,max_mul_min,div_mul_eq_mul_div]

theorem Board.weight_total (h : Board k n ε β f g) :
    ∑ i, weight n f g i ≤ β^2 * Fintype.card ↥f.Z := by
  have hw : (∑ i, max (baseSize n f g) (f.shortfall i:ℝ)) ≤
      ∑ i, (baseSize n f g + (f.shortfall i:ℝ)) :=
    Finset.sum_le_sum fun i _ => max_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_left h.base_nonneg)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hw
  have hu : 6 * errorRate β ≤ β^2 := by
    unfold errorRate
    linarith only [sq_nonneg β,
      pow_le_pow_of_le_one h.range.beta.le h.range.beta_one (by decide : 2 ≤ 7)]
  simp only [weight,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (width_pos G)]
  linarith only [hw,h.base_limit,h.swap.units,h.gaps,
    mul_le_mul_of_nonneg_left h.space h.range.rate_pos.le,
    mul_le_mul_of_nonneg_right hu (mul_nonneg h.count_pos.le (width_pos G).le)]

theorem Board.top_absorb (h : Board k n ε β f g) :
    ∃ E : Finset ↥f.Z, E.card = ⌈β^2 * Fintype.card ↥f.Z⌉₊ ∧
      Fintype.card ↥f.Z * baseSize n f g - Fintype.card g.Node ≤ ∑ i ∈ E, reduction n f g i := by
  have hh := Nat.ceil_pos.mpr (mul_pos (pow_pos h.range.beta 2) h.count_pos)
  have he : ⌈β^2 * Fintype.card ↥f.Z⌉₊ ≤ Fintype.card ↥f.Z :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.count_pos.le
      (pow_le_one₀ h.range.beta.le h.range.beta_one))
  rw [← h.weighted_sum]
  exact Papers.Shared.Draws.top_weight hh he h.reduction_nonneg h.weight_bounds
    (h.weight_total.trans (Nat.le_ceil _))

/-- Include every inactive part as well, without imposing a tie-breaking order. -/
theorem Board.absorb (h : Board k n ε β f g) :
    ∃ E : Finset ↥f.Z, excluded β f g ⊆ E ∧ (E.card:ℝ)+1 ≤ β * Fintype.card ↥f.Z ∧
      Fintype.card ↥f.Z * baseSize n f g - Fintype.card g.Node ≤ ∑ i ∈ E, reduction n f g i := by
  obtain ⟨T,ht,hs⟩ := h.top_absorb
  refine ⟨T ∪ excluded β f g,Finset.subset_union_right,?_,hs.trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun i _ _ => h.reduction_nonneg i))⟩
  have hu := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le T (excluded β f g))
  rw [Nat.cast_add,ht] at hu
  have hc := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg β) h.count_pos.le)
  have hb := mul_le_mul_of_nonneg_right h.range.tiny (mul_pos h.range.beta h.count_pos).le
  linarith only [hu,hc,h.excluded_count,hb,h.enough,
    mul_le_mul_of_nonneg_right h.range.rate_small h.count_pos.le]

end Papers.Paper01.Both
