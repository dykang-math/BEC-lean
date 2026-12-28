module

public import Papers.Shared.Combinatorics.TwoWayRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Realize integer column sums and keep all row sums within one of each other.
There may be no columns at all. -/
theorem equal_rows (h : 0 < Fintype.card I) (d : J → ℕ)
    (hd : ∀ j, d j ≤ Fintype.card I) :
    ∃ B : Finset (I × J), (∀ j, col B j = d j) ∧ ∀ i i', row B i ≤ row B i' + 1 := by
  let x := ((∑ j, d j:ℕ):ℝ) / Fintype.card I
  have hp : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr h
  have hx : 0 ≤ x := by unfold x; positivity
  have he : Fractional (fun _ : I => x) (fun j => (d j:ℝ)) (∑ j, d j)
      (fun _ j => d j / (Fintype.card I:ℝ)) (fun _ _ => 0) := by
    refine ⟨fun _ => ?_,fun j => ?_,?_,?_,fun _ _ => by positivity,fun _ _ => le_rfl,
      fun i j => ?_,by simp⟩
    · simp only [x,div_eq_mul_inv,← Finset.sum_mul,Nat.cast_sum]
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_div_cancel₀ _ hp.ne']
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      exact mul_div_cancel₀ _ hp.ne'
    · rw [Nat.cast_sum]
    rw [add_zero,div_le_one hp]
    exact Nat.cast_le.mpr (hd j)
  obtain ⟨B,_,_,hr,hc⟩ := he.round
  refine ⟨B,fun j => (hc j).exact,?_⟩
  intro i j
  have hs : row B i < row B j + 2 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [((rounds_iff hx).mp (hr i)).2,((rounds_iff hx).mp (hr j)).1]
  omega

end Papers.Shared.Rounding
