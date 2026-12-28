module

public import Papers.Paper01.Bijections.OppositeCosts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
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

/-- Coefficient for two specified row placements, summed over the
opposite endpoints. -/
def toll (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (k : I) (t : J ⊕ W) :=
  fee G ε A i p * (fee G ε A k t * opposite F ε B i p k t)

def rowCost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (i : I) (p : J ⊕ W) (x : V) :=
  ∑ k, ∑ t ∈ Slots B C k, toll G F ε A B i p k t * into G x (choices G ε A k t)

def lineCost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (i : I) (p : J ⊕ W) (k : I) :=
  ∑ t ∈ Slots B C k, edgeCost G (choices G ε A i p) (choices G ε A k t) * opposite F ε B i p k t

theorem toll_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i) (p) (k) (t) :
    0 ≤ toll G F ε A B i p k t :=
  mul_nonneg (fee_nonneg ..) (mul_nonneg (fee_nonneg ..) (opposite_nonneg ..))

theorem toll_symm (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i) (p) (k) (t) :
    toll G F ε A B i p k t = toll G F ε A B k t i p := by
  rw [toll,toll,opposite_symm,mul_left_comm]

theorem row_cost_sum (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (i) (p) :
    (∑ x ∈ choices G ε A i p, rowCost G F ε A B C i p x) = ∑ k, lineCost G F ε A B C i p k := by
  unfold rowCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum,toll,fee,fee,edgeCost,priceOf,priceOf,arcs]
  ring

theorem Lines.row_self (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hp : p ∈ Slots B C i) : lineCost G F ε A B C i p i ≤ 16*ε^58 := by
  apply le_trans _ (h.same_row he hp)
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (opposite_nonneg ..) (edge_one ..)

theorem edge_vanish (G : SimpleGraph V) [DecidableRel G.Adj]
    (hs : S ⊆ U) {W' : Finset V} (hw : Z ⊆ W') (hn : ¬Touch G U W') :
    edgeCost G S Z = 0 := by
  have hh : arcs G S Z = 0 := by
    unfold arcs
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [into_sum]
    exact Finset.sum_eq_zero fun y hy => ite_eq_right fun he => hn ⟨x,hs hx,y,hw hy,he⟩
  rw [edgeCost,hh,mul_zero,mul_zero]

theorem Lines.row_other (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hp : p ∈ Slots B C i) (hne : i ≠ k) :
    lineCost G F ε A B C i p k ≤
      4/(ε*width G) * (4/(ε*width G) * arcs G (A.part i) (A.part k)) * (6/ε) := by
  have he' := he.pos
  have hw := width_pos G
  have hp' : 0 ≤ 4/(ε*width G) := by positivity
  have ha := mul_nonneg hp' (mul_nonneg hp' (arcs_nonneg G (A.part i) (A.part k)))
  have hs := (choices_sub G ε A i p).trans (show A.values i ⊆ A.part i from Finset.sdiff_subset)
  have ht (t : J ⊕ W) : choices G ε A k t ⊆ A.part k :=
    (choices_sub ..).trans Finset.sdiff_subset
  by_cases hc : Touch G (A.part i) (A.part k)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (h.other_row h' he hp hne hc) ha)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht' => mul_le_mul_of_nonneg_right ?_ (opposite_nonneg ..)
    exact mul_le_mul (h.fee_le he hp) (mul_le_mul (h.fee_le he ht')
      (arcs_mono G hs (ht t)) (arcs_nonneg ..) hp')
      (mul_nonneg (priceOf_nonneg _) (arcs_nonneg ..)) hp'
  have hh (t) := edge_vanish G hs (ht t) hc
  simp only [lineCost,hh,zero_mul,Finset.sum_const_zero]
  exact mul_nonneg ha (by positivity)

theorem Lines.row_position (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hp : p ∈ Slots B C i) :
    (∑ x ∈ choices G ε A i p, rowCost G F ε A B C i p x) ≤ 112*Real.sqrt ε := by
  have he' := he.pos
  have hw := width_pos G
  rw [row_cost_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  apply (add_le_add (h'.row_self he hp) (Finset.sum_le_sum
    (s := Finset.univ.erase i) (fun k hk => h.row_other h' he hp (Finset.ne_of_mem_erase hk).symm))).trans
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
  have ha : 0 ≤ 4/(ε*width G) := by positivity
  have hc := h.divided.cut_sum h.toShape i _ (Finset.notMem_erase _ Finset.univ)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc ha) ha)
    (by positivity : 0 ≤ 6/ε))).trans
  rw [show 4/(ε*width G) * (4/(ε*width G) * (ε^60*width G^2)) * (6/ε) =
    96*ε^57 by field_simp; ring]
  linarith only [pow_le_of_le_one he'.le he.one (by decide : 58 ≠ 0),
    pow_le_of_le_one he'.le he.one (by decide : 57 ≠ 0),he.le_sqrt]

end Papers.Paper01.Table
