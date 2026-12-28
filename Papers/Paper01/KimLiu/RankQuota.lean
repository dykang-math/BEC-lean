module

public import Papers.Shared.GraphTheory.RankBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

/-- The fraction of the first q ranks j starting at zero for which j*m < t,
    lower bounded using the first rank and a linear interpolation. -/
def rankQuota (q m t : ℕ) : ℝ :=
  if (q-1)*m < t then 1 else if t = 0 then 0 else
    (max (t:ℝ) m) / (q*m:ℝ)

theorem quota_mono_top (hq : 0 < q) (hm : 0 < m)
    (ht : t ≤ q*m) :
    (t:ℝ) ≤ q*m*rankQuota q m t := by
  unfold rankQuota
  split
  · rw [mul_one];exact_mod_cast ht
  split
  · subst t;simp
  rw [mul_div_cancel₀ _ (by positivity)]
  exact le_max_left _ _

theorem quota_first (hq : 0 < q) (hm : 0 < m) (ht : 0 < t) :
    (m:ℝ) ≤ q*m*rankQuota q m t := by
  unfold rankQuota
  split
  · rw [mul_one];exact_mod_cast Nat.le_mul_of_pos_left m hq
  simp only [Nat.ne_of_gt ht,↓reduceIte]
  rw [mul_div_cancel₀ _ (by positivity)]
  exact le_max_right _ _

theorem quota_unit (hq : 0 < q) (hm : 0 < m) (t : ℕ) :
    rankQuota q m t ∈ Set.Icc (0:ℝ) 1 := by
  unfold rankQuota
  split
  · exact ⟨zero_le_one,le_rfl⟩
  rename_i he
  split
  · exact ⟨le_rfl,zero_le_one⟩
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  have hh := (le_of_not_gt he).trans (Nat.mul_le_mul_right m (Nat.sub_le q 1))
  exact max_le (by exact_mod_cast hh) (by exact_mod_cast Nat.le_mul_of_pos_left m hq)

theorem rankQuota_rank (hq : 0 < q) (hm : 0 < m) (t : ℕ) :
    RankShare q m t (rankQuota q m t) := by
  refine ⟨(quota_unit hq hm t).2,fun j hj => ?_⟩
  unfold rankQuota
  split
  · rename_i h
    have hl : q-1 < j := lt_of_mul_lt_mul_right (h.trans_le hj) (Nat.zero_le _)
    rw [mul_one]
    exact_mod_cast (show q ≤ j by omega)
  split
  · simp
  rename_i ht
  have hp : 0 < j := by by_contra! h; rw [show j = 0 by omega,zero_mul] at hj; omega
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_left_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left (max_le (by exact_mod_cast hj)
    (by exact_mod_cast Nat.le_mul_of_pos_left m hp)) (by positivity)

end Papers.Paper01.KimLiu
