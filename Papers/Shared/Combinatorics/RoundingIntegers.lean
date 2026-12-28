module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {x y : ℝ} {m n : ℕ}

/-- One of the two nearest integers bracketing a nonnegative margin. -/
def Rounds (x : ℝ) (n : ℕ) := n = ⌊x⌋₊ ∨ n = ⌈x⌉₊

theorem rounds_iff (hx : 0 ≤ x) : Rounds x n ↔ x < (n : ℝ)+1 ∧ (n : ℝ) < x+1 := by
  constructor
  · rintro (rfl|rfl)
    · exact ⟨Nat.lt_floor_add_one _,by linarith only [Nat.floor_le hx]⟩
    exact ⟨by linarith only [Nat.le_ceil x],Nat.ceil_lt_add_one hx⟩
  rintro ⟨hl,hu⟩
  rcases le_or_gt (n : ℝ) x with he|he
  · exact Or.inl ((Nat.floor_eq_iff hx).mpr ⟨he,hl⟩).symm
  have hp : 0 < n := Nat.cast_pos.mp (hx.trans_lt he)
  right
  symm
  apply (Nat.ceil_eq_iff hp.ne').mpr
  rw [Nat.cast_sub (show 1 ≤ n from hp),Nat.cast_one]
  exact ⟨by linarith only [hu],he.le⟩

theorem Rounds.exact (h : Rounds (m : ℝ) n) : n = m := by
  simpa [Rounds] using h

theorem Rounds.zero (h : Rounds 0 n) : n = 0 := by
  simpa [Rounds] using h

theorem Rounds.complement (h : Rounds x n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x + y = (m : ℝ)) :
    n ≤ m ∧ Rounds y (m-n) := by
  have ht := (rounds_iff hx).mp h
  have hn : n < m+1 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [he,hy,ht.2]
  have hn' := Nat.lt_succ_iff.mp hn
  refine ⟨hn',(rounds_iff hy).mpr ?_⟩
  rw [Nat.cast_sub hn']
  constructor <;> linarith only [he,ht.1,ht.2]

theorem rounds_of_extra (hx : 0 ≤ x) {p : Prop} [Decidable p]
    (he : (if p then 1 else 0) + n = ⌈x⌉₊) (hp : p → 0 < (⌈x⌉₊ : ℝ) - x) :
    Rounds x n := by
  by_cases h : p
  · rw [ite_eq_left h] at he
    have ht : 1 + (n : ℝ) = ⌈x⌉₊ := by exact_mod_cast he
    rw [rounds_iff hx]
    constructor <;> linarith only [ht,hp h,Nat.ceil_lt_add_one hx]
  rw [ite_eq_right h,Nat.zero_add] at he
  exact Or.inr he

variable {I : Type*} [Fintype I] {x : I → ℝ}

def slack (x : ℝ) := (⌈x⌉₊ : ℝ)-x

theorem slack_nonneg (x : ℝ) : 0 ≤ slack x := sub_nonneg.mpr (Nat.le_ceil x)

theorem slack_lt_one (h : 0 ≤ y) : slack y < 1 := by
  unfold slack
  linarith only [Nat.ceil_lt_add_one h]

theorem ceiling_total (h : ∑ i, x i = (m : ℝ)) : m ≤ ∑ i, ⌈x i⌉₊ := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← h,Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => Nat.le_ceil _

theorem slack_sum (h : ∑ i, x i = (m : ℝ)) :
    ∑ i, slack (x i) = (↑((∑ i, ⌈x i⌉₊)-m) : ℝ) := by
  rw [Nat.cast_sub (ceiling_total h),Nat.cast_sum,← h]
  unfold slack
  rw [Finset.sum_sub_distrib]

end Papers.Shared.Rounding
