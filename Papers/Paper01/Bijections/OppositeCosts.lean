module

public import Papers.Paper01.Bijections.FixedEndpoints
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}

/-- The remaining pairs of row slots after single-slot requirements. -/
def together (i : I) (p : J ⊕ W) (k : I) (t : J ⊕ W) :=
  i ≠ k ∨ (p.isLeft ∧ t.isLeft ∧ p ≠ t)

def opposite (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (i : I) (p : J ⊕ W) (k : I) (t : J ⊕ W) :=
  if together i p k t then edgeCost F (targets F ε B i p) (targets F ε B k t) else 0

omit [Fintype J] in
theorem opposite_symm (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i) (p : J ⊕ W) (k) (t) :
    opposite F ε B i p k t = opposite F ε B k t i p := by
  have hh : together i p k t ↔ together k t i p := by
    simp only [together,ne_comm (a := i),ne_comm (a := p)]
    exact or_congr Iff.rfl (and_left_comm)
  rw [opposite,opposite,hh,edge_symm]

omit [Fintype J] in
theorem opposite_nonneg (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i) (p : J ⊕ W) (k) (t) :
    0 ≤ opposite F ε B i p k t := by
  unfold opposite
  split
  · exact edge_nonneg ..
  exact le_rfl

omit [Fintype J] in
theorem opposite_le (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i) (p : J ⊕ W) (k) (t) :
    opposite F ε B i p k t ≤ edgeCost F (targets F ε B i p) (targets F ε B k t) := by
  unfold opposite
  split
  · exact le_rfl
  exact edge_nonneg ..

omit [Fintype J] in
theorem same_fixed (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i) (u : W) (t) : opposite F ε B i (.inr u) i t = 0 := by
  simp [opposite,together]

omit [Fintype J] in
theorem same_slot (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ)
    (B : Side W J I) (i) (p) : opposite F ε B i p i p = 0 := by
  simp [opposite,together]

theorem Lines.other_cells (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hc : C i j) (k : I) :
    ∑ l ∈ (line C k).erase j, opposite F ε B i (.inl j) k (.inl l) ≤ 16*ε^58 := by
  refine (Finset.sum_le_sum (fun l _ => opposite_le F ε B i (.inl j) k (.inl l))).trans ?_
  exact h.divided.cell_sum h.toShape he (cell_sub F ε B i j) (h.price_cell he hc)
    ((line C k).erase j) (Finset.notMem_erase _ _) (fun l => targets F ε B k (.inl l))
    (fun l _ => cell_sub ..) (fun _ hl => h.price_cell he
      (mem_line.mp (Finset.mem_of_mem_erase hl)))

theorem Lines.same_row (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hp : p ∈ Slots B C i) :
    ∑ t ∈ Slots B C i, opposite F ε B i p i t ≤ 16*ε^58 := by
  have he' := he.pos
  cases p with
  | inr y =>
    simp only [same_fixed,Finset.sum_const_zero]
    positivity
  | inl j =>
    have hj := Finset.inl_mem_disjSum.mp hp
    rw [Slots,Finset.sum_disjSum,← Finset.add_sum_erase _ _ hj]
    have ht (v) : opposite F ε B i (.inl j) i (.inr v) = 0 := by
      rw [opposite_symm,same_fixed]
    simp only [ht,Finset.sum_const_zero,add_zero,same_slot,zero_add]
    exact h.other_cells he (mem_line.mp hj) i

theorem Lines.cell_to_row (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hc : C i j) (k : I) :
    ∑ t ∈ Slots B C k, opposite F ε B i (.inl j) k t ≤ 5 := by
  rw [Slots,Finset.sum_disjSum,show (5:ℝ) = (1+1)+3 by norm_num]
  apply add_le_add
  · have hh := (h.other_cells he hc k).trans he.edge_small
    by_cases hj : j ∈ line C k
    · rw [← Finset.add_sum_erase _ _ hj]
      exact add_le_add ((opposite_le ..).trans (edge_one ..)) hh
    rw [Finset.erase_eq_of_notMem hj] at hh
    exact hh.trans (by norm_num)
  refine le_trans (Finset.sum_le_sum ?_)
    (h.from_cell he (cell_sub F ε B i j) (h.price_cell he hc) k)
  intro y _
  exact (opposite_le F ε B i (.inl j) k (.inr y)).trans_eq
    ((edge_symm F _ _).trans (edge_given F y _))

theorem Lines.fixed_cells (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (i k : I) (u : W) :
    ∑ j ∈ line C k, opposite F ε B i (.inr u) k (.inl j) ≤ 4/ε := by
  have hw := width_pos F
  have he' := he.pos
  have hu (j) : opposite F ε B i (.inr u) k (.inl j) ≤ hit F u (targets F ε B k (.inl j)) :=
    (opposite_le ..).trans_eq (edge_given F u _)
  apply (Finset.sum_le_sum (s := line C k) (fun j _ => hu j)).trans
  apply (h.divided.hit_sum F u _ (fun j => targets F ε B k (.inl j)) (fun j _ => cell_sub ..)
    (by positivity : 0 ≤ 4/(ε*width F)) (fun j hj => h.price_cell he (mem_line.mp hj))).trans_eq
  field_simp

theorem Lines.fixed_ends (h : Lines G F ε T A B C) (hu : u ∈ B.batch i)
    (hne : i ≠ k) (ht : Touch G (A.part i) (A.part k)) :
    ∑ v ∈ B.batch k, opposite F ε B i (.inr u) k (.inr v) ≤ 2*T := by
  have hh := h.across i k hne ht u hu
  rw [into_sum] at hh
  apply le_trans _ hh
  exact Finset.sum_le_sum fun v _ => (opposite_le F ε B i (.inr u) k (.inr v)).trans_eq
    ((edge_given F u _).trans (hit_given F u v))

theorem Lines.other_row (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hp : p ∈ Slots B C i) (hne : i ≠ k) (ht : Touch G (A.part i) (A.part k)) :
    ∑ t ∈ Slots B C k, opposite F ε B i p k t ≤ 6/ε := by
  cases p with
  | inl j =>
    apply (h'.cell_to_row he (mem_line.mp (Finset.inl_mem_disjSum.mp hp)) k).trans
    rw [le_div_iff₀ he.pos]
    linarith only [he.one]
  | inr u =>
    rw [Slots,Finset.sum_disjSum]
    apply (add_le_add (h'.fixed_cells he i k u)
      (h.fixed_ends (Finset.inr_mem_disjSum.mp hp) hne ht)).trans
    simp only [div_eq_mul_inv]
    linarith only [he.test_inv]

end Papers.Paper01.Table
