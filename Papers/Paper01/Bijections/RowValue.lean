module

public import Papers.Paper01.Bijections.RowTotals
public import Papers.Paper01.Bijections.ResourceCosts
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


omit [Fintype W] [Fintype I] [Fintype J] in
theorem smaller_into (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (hs : S ⊆ U) :
    into G x S ≤ into G x U := by
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) hs))

theorem value_line (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (i k : I) (hx : x ∈ A.values i)
    (ht : Touch G (A.part i) (A.part k) →
      (∑ p ∈ Slots B C i, ∑ t ∈ Slots B C k, toll G F ε A B i p k t) ≤ α) :
    (∑ p ∈ Slots B C i, ∑ t ∈ Slots B C k,
      toll G F ε A B i p k t * into G x (choices G ε A k t)) ≤ α * into G x (A.values k) := by
  have hm (t : J ⊕ W) := smaller_into G x (choices_sub G ε A k t)
  apply (Finset.sum_le_sum (s := Slots B C i) fun p _ => Finset.sum_le_sum (s := Slots B C k)
    fun t _ => mul_le_mul_of_nonneg_left (hm t) (toll_nonneg G F ε A B i p k t)).trans
  simp only [← Finset.sum_mul]
  by_cases hn : Touch G (A.part i) (A.part k)
  · exact mul_le_mul_of_nonneg_right (ht hn) (into_nonneg ..)
  have hz : into G x (A.values k) = 0 := by
    rw [into_sum]
    exact Finset.sum_eq_zero fun y hy => ite_eq_right fun hxy =>
      hn ⟨x,(mem_values.mp hx).1,y,(mem_values.mp hy).1,hxy⟩
  rw [hz,mul_zero,mul_zero]

theorem Lines.row_value (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hx : x ∈ A.values i) :
    ∑ p ∈ Slots B C i, rowCost G F ε A B C i p x ≤ 1792*Real.sqrt ε := by
  have hw := width_pos G
  have ht : 0 ≤ T := le_trans zero_le_one he.test
  have he' := he.pos
  unfold rowCost
  rw [Finset.sum_comm,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  apply (add_le_add (value_line G F ε A B C i i hx (fun _ => h.toll_self h' he i))
    (Finset.sum_le_sum (s := Finset.univ.erase i) (fun k hk =>
      value_line G F ε A B C i k hx (h.toll_other h' he (Finset.ne_of_mem_erase hk).symm)))).trans
  rw [← Finset.mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    ((into_le_degree G x (A.values i)).trans (degree_lt_width G x).le) (by positivity))
    (mul_le_mul_of_nonneg_left (h.divided.neighbor_sum h.toShape he hx _
      (Finset.notMem_erase i Finset.univ)) (by positivity))).trans
  rw [div_mul_cancel₀ _ hw.ne',show 256*T/width G * (4*ε*width G) = 1024*(ε*T)
    by field_simp; ring]
  linarith only [pow_le_of_le_one he'.le he.one (by decide : 58 ≠ 0),he.le_sqrt,he.sqrt]

theorem Lines.row_small (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) :
    SmallCost G ε A B C (rowCost G F ε A B C) (1792*Real.sqrt ε) := by
  refine ⟨fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (toll_nonneg ..) (into_nonneg ..),?_,fun _ _ hx => h.row_value h' he hx⟩
  exact fun _ _ hp => (h.row_position h' he hp).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end Papers.Paper01.Table
