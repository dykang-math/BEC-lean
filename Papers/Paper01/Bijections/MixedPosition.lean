module

public import Papers.Paper01.Bijections.RowValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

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


/-- Fixed vertices still eligible for a conflict from the other side. -/
def mixSet (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (i : I) (p : J ⊕ W) (l : J) : Finset V :=
  match p with
  | .inl j => if j = l then ∅ else A.batch l
  | .inr _ => mild G ε A i l

def mixCost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (x : V) :=
  ∑ l, fee G ε A i p * (into G x (mixSet G ε A i p l) *
    edgeCost F (targets F ε B i p) (B.values l))

omit [Fintype I] in
theorem Lines.price_values (h : Lines G F ε T A B C) (he : Room ε T) (i) :
    priceOf (A.values i) ≤ 4/(ε*width G) := by
  have hw := width_pos G
  have he' := he.pos
  apply (h.price_full he i).trans
  field_simp
  linarith only [he.one]

theorem mix_sum (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i) (p) :
    (∑ x ∈ choices G ε A i p, mixCost G F ε A B i p x) =
    ∑ l, (∑ z ∈ mixSet G ε A i p l, hit G z (choices G ε A i p)) *
      edgeCost F (targets F ε B i p) (B.values l) := by
  unfold mixCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,hit_sum,arcs_symm,mul_assoc]
  rfl

theorem Lines.mix_position (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hp : p ∈ Slots B C i) :
    ∑ x ∈ choices G ε A i p, mixCost G F ε A B i p x ≤ 48*ε := by
  rw [mix_sum]
  cases p with
  | inl j =>
    have hc := mem_line.mp (Finset.inl_mem_disjSum.mp hp)
    have hh := h'.divided.cell_sum h'.toShape he (cell_sub F ε B i j) (h'.price_cell he hc)
      (Finset.univ.erase j) (Finset.notMem_erase _ _) B.values
      (fun _ _ => Finset.sdiff_subset) (fun _ _ => h'.price_values he _)
    have hb (l) := h.from_cell he (i := i)
      ((choices_sub G ε A i (.inl j : J ⊕ W)).trans Finset.sdiff_subset) (h.fee_le he hp) l
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [mixSet,ite_true,Finset.sum_empty,zero_mul,zero_add]
    apply le_trans _ (show 3 * (16 * ε ^ 58) ≤ 48*ε by
      linarith only [pow_le_of_le_one he.pos.le he.one (by decide : 58 ≠ 0)])
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hl).symm]
    exact mul_le_mul_of_nonneg_right (hb l) (edge_nonneg ..)
  | inr u =>
    have he' := he.pos
    have hh := mul_le_mul_of_nonneg_left (h'.from_given he u) (by positivity : 0 ≤ 6*ε)
    rw [Finset.mul_sum] at hh
    apply le_trans _ (hh.trans (by linarith only [he.pos]))
    refine Finset.sum_le_sum fun l _ => ?_
    rw [at_batch,mixSet,targets,edge_given]
    exact mul_le_mul_of_nonneg_right (h.from_mild he i l) (hit_nonneg ..)

end Papers.Paper01.Table
