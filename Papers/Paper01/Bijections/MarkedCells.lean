module

public import Papers.Paper01.Bijections.OldNeighbors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

variable {φ : ↥A.fixed ≃ ↥B.fixed} {R : V → W → Prop}

def special (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i : I) (j : J) :=
  (markedSet G ε A i j).Nonempty ∨ (markedSet F ε B j i).Nonempty

def exceptions (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) (i : I) :=
  (line C i).filter (special G F ε A B i)

omit [Fintype J] in
theorem Divided.frequency (h : Divided A) (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : Room ε T) (x : V) :
    ((Finset.univ.filter fun i => ε^15 * width G < into G x (A.part i)).card:ℝ) ≤ rate ε := by
  let S := Finset.univ.filter fun i => ε^15 * width G < into G x (A.part i)
  have hm := Finset.sum_le_sum (s := S) (fun i hi =>
    (show ε^15 * width G < into G x (A.part i) from (Finset.mem_filter.mp hi).2).le)
  rw [Finset.sum_const,nsmul_eq_mul,disjoint_into G x _ _ h.distinct] at hm
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos he.pos 15) (width_pos G))
  exact (hm.trans ((into_le_degree G x _).trans (degree_lt_width G x).le)).trans_eq
    (inv_mul_cancel_left₀ (pow_pos he.pos _).ne' _).symm

omit [Fintype I] in
theorem Lines.exceptions_le (h : Lines G F ε T A B C) (hd : Divided B)
    (he : Room ε T) (i : I) (hb : ((B.batch i).card:ℝ) ≤ ε^30*width G) :
    ((exceptions G F ε A B C i).card:ℝ) ≤ 2*ε^15*width G := by
  let S := fun y => Finset.univ.filter fun j => ε^15*width F < into F y (B.part j)
  have hh : exceptions G F ε A B C i ⊆ markedColumns G ε A C i ∪ (B.batch i).biUnion S := by
    intro j hj
    obtain ⟨hj,hm|hm⟩ := Finset.mem_filter.mp hj
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hm⟩)
    obtain ⟨y,hy⟩ := hm
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)
  have hr : 0 ≤ rate ε := inv_nonneg.mpr (pow_nonneg he.pos.le _)
  have ha := (Blocks.card_biUnion_real (B.batch i) S
    (fun y _ => hd.frequency F he y)).trans (mul_le_mul_of_nonneg_right hb hr)
  have ht := (h.marks he i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.pos.le he.one (by decide : 15 ≤ 45))
      (width_pos G).le)
  apply ((Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card hh).trans (Finset.card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply (add_le_add ht ha).trans_eq
  have hp := he.pos
  rw [rate,show (30:ℕ) = 15+15 by decide,pow_add]
  field_simp
  ring

end Papers.Paper01.Table
