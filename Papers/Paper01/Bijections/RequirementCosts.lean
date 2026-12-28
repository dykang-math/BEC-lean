module

public import Papers.Paper01.Bijections.Requirements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

theorem flag_sum {α : Type*} (S : Finset α) (p : α → Prop) :
    (∑ x ∈ S, flag (p x)) = ((S.filter p).card:ℝ) := by
  simp only [flag,Finset.sum_boole]

omit [Fintype I] in
theorem Lines.req_position (h : Lines G F ε T A B C) (hd : Divided B) (he : Room ε T)
    (hp : p ∈ Slots B C i) :
    (∑ x ∈ choices G ε A i p, fee G ε A i p * flag (violation G F ε A B i p x)) ≤
      2*ε^2 := by
  rw [← Finset.mul_sum,flag_sum]
  by_cases hm : Marked G ε A i p
  · rw [Finset.filter_eq_empty_iff.mpr (fun _ _ hv => hv.1 hm),Finset.card_empty,
      Nat.cast_zero,mul_zero]
    positivity
  let U := Finset.univ.filter (requiresAt F ε B p)
  have hh : (choices G ε A i p).filter (violation G F ε A B i p) ⊆
      U.biUnion (blockedValues G A i) := by
    intro x hx
    obtain ⟨ha,_,j,hj,hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,
      Finset.mem_filter.mpr ⟨choices_sub _ _ _ _ _ ha,hx⟩⟩
  have hb := Blocks.card_biUnion_real U (blockedValues G A i)
    (fun j hj => h.light_requirement he hp hm (Finset.mem_filter.mp hj).2)
  have he' := he.pos
  have hw := width_pos G
  apply (mul_le_mul (h.full_fee he hm) ((Nat.cast_le.mpr (Finset.card_le_card hh)).trans
    (hb.trans (mul_le_mul_of_nonneg_right (hd.requirements he p) (by positivity))))
      (by positivity) (by positivity)).trans_eq
  field_simp

theorem Lines.req_count (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (i : I) (j : J) :
    (((Slots B C i).filter (fun p => requiresAt F ε B p j)).card:ℝ) ≤ 3 := by
  have hs : (Slots B C i).filter (fun p => requiresAt F ε B p j) ⊆
      ({j} : Finset J).disjSum (markedSet F ε B j i) := by
    rintro (l|y) hp
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2)
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hp
    have ht : ε*width F < into F y (B.part j) := hv
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mp hu,
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one he.pos.le he.one (by decide : 15 ≠ 0))
        (width_pos F).le).trans_lt ht⟩)
  have hc := Finset.card_le_card hs
  rw [Finset.card_disjSum,Finset.card_singleton] at hc
  have hh := h.few j i
  exact_mod_cast (show ((Slots B C i).filter (fun p => requiresAt F ε B p j)).card ≤ 3 by omega)

theorem Lines.req_value (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hx : x ∈ A.values i) :
    (∑ p ∈ Slots B C i, fee G ε A i p * flag (violation G F ε A B i p x)) ≤ 24*ε := by
  let U := Finset.univ.filter fun j => sees G (A.batch j) x
  have hu : (U.card:ℝ) ≤ 4*ε*width G := by
    rw [show (U.card:ℝ) = ∑ j, flag (sees G (A.batch j) x) from (flag_sum _ _).symm]
    exact (Finset.sum_le_sum fun _ _ => sees_le ..).trans (h.batch_degree h.divided he hx)
  let Y := fun j => (Slots B C i).filter (fun p => requiresAt F ε B p j)
  have hs : (Slots B C i).filter (fun p => violation G F ε A B i p x) ⊆ U.biUnion Y := by
    intro p hp
    obtain ⟨ht,_,j,hj,hv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,
      Finset.mem_filter.mpr ⟨ht,hj⟩⟩
  have hU : ((U.biUnion Y).card:ℝ) ≤ U.card * (3:ℝ) := by
    apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum (s := U) (fun j _ => h'.req_count he i j)).trans_eq
      (by rw [Finset.sum_const,nsmul_eq_mul])
  have hb := ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hs)).trans hU
  have hw := width_pos G
  simp only [flag,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  apply (Finset.sum_le_sum (fun p hp => h.full_fee he (Finset.mem_filter.mp hp).2.1)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hb.trans
    (mul_le_mul_of_nonneg_right hu (by norm_num))) (by positivity : (0:ℝ) ≤ 2/width G)).trans_eq
  field_simp
  ring

end Papers.Paper01.Table
