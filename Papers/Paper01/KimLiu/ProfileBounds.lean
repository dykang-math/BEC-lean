module

public import Papers.Paper01.KimLiu.HostExtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

theorem Scales.order (b : Scales d n m p a h z) :
    (d+1)*m ≤ n+1 ∧ n+1 < (d+1)*(m+1) := by
  rw [b.div]
  exact ⟨Nat.mul_div_le _ _, (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mp (Nat.lt_succ_self _))⟩

variable (P : Profile G c d t m p a h z)
include P

theorem Profile.room_sizes :
    1 ≤ h ∧ 1 ≤ a ∧ d+1 ≤ a ∧ d+1 ≤ h ∧ 100*a ≤ h ∧ 100*(d+1)*a ≤ h ∧
      100*h ≤ m ∧ 100*h ≤ z := by
  obtain ⟨ha,_,has,hb,hm,hz⟩ := P.scale.chain
  have := P.scale.dim
  have hs := (Nat.mul_le_mul_right a (Nat.le_mul_of_pos_right 100 (Nat.succ_pos d))).trans hb
  exact ⟨by omega,ha,by omega,by omega,hs,hb,hm,hz⟩

theorem Profile.budget : (d+1)*a + 1 ≤ h := by
  have hu := P.scale.chain.2.2.2.1
  rw [mul_assoc] at hu
  have : 0 < (d+1)*a := Nat.mul_pos (Nat.succ_pos d) P.scale.chain.1
  omega

theorem Profile.last_lower : t*m ≤ (cell c none).card + h := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => P.upper i
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_add] at hsum
  have he := cell_sum c
  rw [Fintype.sum_option] at he
  have hle := P.scale.order.1
  rw [← P.total,add_mul] at hle
  have hsz := Nat.mul_le_mul_right a (show Fintype.card I ≤ d+1 by have := P.total; omega)
  have := P.budget
  omega

theorem Profile.last_upper : (cell c none).card ≤ t*m + 2*h := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => P.lower i
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Finset.card_univ] at hsum
  have he := cell_sum c
  rw [Fintype.sum_option] at he
  have hle := P.scale.order.2
  rw [mul_add,mul_one,← P.total,add_mul] at hle
  have hsz := Nat.mul_le_mul_right a (show Fintype.card I ≤ d+1 by have := P.total; omega)
  have := P.budget
  have := P.total
  have := P.room_sizes.2.2.2.1
  omega

omit [Fintype I] P in
theorem good_miss (hx : x ∉ exceptional G c a) {i : I} (hi : c x ≠ some i) :
    miss G x (cell c (some i)) ≤ 2*a :=
  le_of_not_gt fun he => hx (mem_exceptional.mpr ⟨i,hi,he⟩)

theorem Profile.exceptional_miss (hx : x ∈ exceptional G c a) :
    miss G x (cell c none) + a ≤ m := by
  obtain ⟨i,_,hi⟩ := mem_exceptional.mp hx
  have hd : Disjoint (cell c none) (cell c (some i)) := by
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have := (mem_cell.mp hy).symm.trans (mem_cell.mp hz)
    contradiction
  have := (miss_add G x hd).le.trans (P.missing _ _)
  omega

theorem Profile.primary_miss (hx : c x ≠ none) :
    miss G x (cell c none) ≤ 5*h := by
  cases he : c x with
  | none => exact (hx he).elim
  | some i => exact P.cross x i he _ fun y hy => by simp [mem_cell.mp hy]

theorem Profile.other_miss {i : I} (hx : c x ≠ some i)
    (he : c x ≠ none ∨ x ∉ exceptional G c a) : miss G x (cell c (some i)) ≤ 5*h := by
  rcases he with he | he
  · cases hj : c x with
    | none => exact (he hj).elim
    | some j =>
      exact P.cross _ j hj _ fun y hy he => hx (hj.trans (he.symm.trans (mem_cell.mp hy)))
  · have := good_miss he hx
    have := P.scale.chain.2.2.1
    omega

end Papers.Paper01.KimLiu
