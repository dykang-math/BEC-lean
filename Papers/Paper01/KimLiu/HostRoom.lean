module

public import Papers.Paper01.KimLiu.ProfileBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A bad vertex in the last part must be the only bad vertex in the demand. -/
def Safe {W I : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (a : ℕ) (U : Finset W) : Prop :=
  ∀ x ∈ U, c x = none → x ∈ exceptional G c a →
    ∀ y ∈ U, y ∈ exceptional G c a → y = x

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

variable (P : Profile G c d t m p a h z)
include P

theorem Profile.common_last (hu : U.card ≤ d+1)
    (ht : (U.filter fun x => c x = none).card < t) :
    2*h < (commonIn G U (cell c none)).card := by
  have hh : ∑ x ∈ U, miss G x (cell c none) ≤
      ∑ x ∈ U, (5*h + if c x = none then m else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · exact (P.missing _ _).trans (Nat.le_add_left _ _)
    · rename_i h
      exact (P.primary_miss h).trans (Nat.le_add_right _ _)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul] at hh
  have hx := (common_lower G U (cell c none)).trans (Nat.add_le_add_left hh _)
  have hl := P.last_lower
  have le := Nat.mul_le_mul_right m (show (U.filter fun x => c x = none).card + 1 ≤ t from ht)
  rw [add_mul,one_mul] at le
  have hsize := P.scale.below
  have hz := Nat.mul_le_mul_right (5*h) hu
  rw [mul_left_comm (d+1)] at hz
  rw [mul_assoc] at hsize
  have hh' : h ≤ (d+1)*h := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  have := P.room_sizes.1
  omega

theorem Profile.common_primary {i : I} (hu : U.card ≤ d+1)
    (hout : ∀ x ∈ U, c x ≠ some i) (hs : Safe G c a U) :
    2*h < (commonIn G U (cell c (some i))).card := by
  have hl := P.lower i
  obtain ⟨hh,ha,_,_,ha',h₁,_,_⟩ := P.room_sizes
  by_cases hb : ∃ x ∈ U, c x = none ∧ x ∈ exceptional G c a
  · obtain ⟨x,hx,hcx,he⟩ := hb
    have hlo := P.enter x i (hout _ hx)
    have hb : ∀ y ∈ U.erase x, miss G y (cell c (some i)) ≤ 2*a := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      exact good_miss (fun hw => hne (hs _ hx hcx he _ hy hw)) (hout _ hy)
    have hw := Finset.sum_le_sum hb
    rw [Finset.sum_const,smul_eq_mul] at hw
    have hv := common_lower G U (cell c (some i))
    rw [← Finset.add_sum_erase _ _ hx] at hv
    have := hits_miss G x (cell c (some i))
    have ht := hw.trans (Nat.mul_le_mul_right (2*a) (Finset.card_erase_le.trans hu))
    rw [mul_left_comm (d+1)] at ht
    rw [mul_assoc] at h₁
    omega
  · have hm := common_lower_uniform G (U := U) (S := cell c (some i)) (m := 5*h)
      (fun x hx => P.other_miss (hout _ hx) (or_iff_not_imp_left.mpr
        (fun hn he => hb ⟨x,hx,not_not.mp hn,he⟩)))
    have hsize := P.scale.below
    have hz := Nat.mul_le_mul_right (5*h) hu
    rw [mul_left_comm (d+1)] at hz
    rw [mul_assoc] at hsize
    have hh' : h ≤ (d+1)*h := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
    omega

theorem Profile.fresh {i : Option I} (ha : A.card ≤ h)
    (hu : 2*h < (commonIn G U (cell c i)).card) :
    ∃ x ∉ A, c x = i ∧ x ∉ exceptional G c a ∧ ∀ y ∈ U, G.Adj x y := by
  have hs := (Finset.card_union_le A (exceptional G c a)).trans (Nat.add_le_add ha P.rare)
  have := P.scale.chain.2.2.1
  obtain ⟨x,hx,hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hs.trans_lt (show h+a < (commonIn G U (cell c i)).card by omega))
  obtain ⟨h₁,h₂⟩ := mem_commonIn.mp hx
  rw [Finset.mem_union,not_or] at hx'
  exact ⟨x,hx'.1,mem_cell.mp h₁,hx'.2,h₂⟩

theorem Profile.room : Room G c d t h := by
  intro U A i hu ha hi
  have hc : 2*h < (commonIn G U (cell c i)).card := by
    cases i with
    | none => exact P.common_last (Nat.le_succ_of_le hu) hi
    | some i =>
      exact P.common_primary (Nat.le_succ_of_le hu) (fun x hx => (hi x hx).2)
        (fun x hx h => ((hi x hx).1 h).elim)
  obtain ⟨x,hx,he,_,hs⟩ := P.fresh ha.le hc
  exact ⟨x,hx,he,hs⟩

end Papers.Paper01.KimLiu
