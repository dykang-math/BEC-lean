module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

noncomputable section

namespace Papers.Shared.Intervals

open scoped Classical

variable {N c : ℕ}

/-- Attach the remainder of Euclidean division to the last full interval. -/
def index (hc : 0 < c) (h : c ≤ N) (p : Fin N) : Fin (N / c) :=
  ⟨min (p.val / c) (N / c - 1), by have := Nat.div_pos h hc; omega⟩

def stop (N c : ℕ) (j : Fin (N / c)) : ℕ :=
  if j.val + 1 = N / c then N else (j.val + 1) * c

theorem stop_bounds (hc : 0 < c) (j : Fin (N / c)) :
    j.val * c + c ≤ stop N c j ∧ stop N c j ≤ N ∧ stop N c j < j.val * c + 2 * c := by
  have ha := (Nat.mul_le_mul_right c j.isLt).trans (Nat.div_mul_le_self N c)
  unfold stop
  split
  · next h =>
    have hb := Nat.lt_div_mul_add (a := N) hc
    rw [← h, Nat.succ_mul] at hb
    rw [Nat.succ_mul] at ha
    omega
  · rw [Nat.succ_mul] at ha ⊢
    omega

theorem index_eq (hc : 0 < c) (h : c ≤ N) (p : Fin N) (j : Fin (N / c)) :
    index hc h p = j ↔ p.val ∈ Finset.Ico (j.val * c) (stop N c j) := by
  rw [Fin.ext_iff, Finset.mem_Ico, ← Nat.le_div_iff_mul_le hc]
  have hj := j.isLt
  change min (p.val / c) (N / c - 1) = j.val ↔ _
  unfold stop
  split
  · omega
  · rw [← Nat.div_lt_iff_lt_mul hc]
    omega

theorem card_fiber (hc : 0 < c) (h : c ≤ N) (j : Fin (N / c)) :
    (Finset.univ.filter fun p => index hc h p = j).card = stop N c j - j.val * c := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun p _ => p.val) (fun p hp =>
    (index_eq hc h p j).mp (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ he => Fin.val_injective he) ?_
  intro i hi
  have hu := (Finset.mem_Ico.mp hi).2.trans_le (stop_bounds hc j).2.1
  exact ⟨⟨i,hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (index_eq hc h _ j).mpr hi⟩, rfl⟩

theorem partition (hc : 0 < c) (h : c ≤ N) :
    Function.Surjective (index hc h) ∧ ∀ j,
      c ≤ (Finset.univ.filter fun p => index hc h p = j).card ∧
      (Finset.univ.filter fun p => index hc h p = j).card < 2 * c := by
  have hs (j : Fin (N / c)) := stop_bounds hc j
  constructor
  · intro j
    have hpos : 0 < (Finset.univ.filter fun p => index hc h p = j).card := by
      rw [card_fiber]
      specialize hs j
      omega
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
    exact ⟨p,(Finset.mem_filter.mp hp).2⟩
  · intro j
    rw [card_fiber]
    specialize hs j
    omega

end Papers.Shared.Intervals
