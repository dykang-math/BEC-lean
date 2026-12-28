module

public import Papers.Paper01.Bijections.MixedPosition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}


theorem Lines.mix_cells (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (i : I) (x : V) (l : J) :
    (∑ j ∈ line C i, fee G ε A i (.inl j : J ⊕ W) *
      (into G x (mixSet G ε A i (.inl j : J ⊕ W) l) *
        edgeCost F (targets F ε B i (.inl j)) (B.values l))) ≤
      64/width G * into G x (A.batch l) := by
  have hw := width_pos G
  have he' := he.pos
  have hz := into_nonneg G x (A.batch l)
  have hh := h'.divided.cell_sum h'.toShape he (i := l) Finset.sdiff_subset
    (h'.price_values he l) ((line C i).erase l) (Finset.notMem_erase _ _)
    (fun j => targets F ε B i (.inl j)) (fun _ _ => cell_sub ..)
    (fun _ hj => h'.price_cell he (mem_line.mp (Finset.mem_of_mem_erase hj)))
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hz)
    (by positivity : 0 ≤ 4/(ε*width G))
  rw [show 4/(ε*width G) * (into G x (A.batch l) * (16*ε^58)) =
    64/width G * into G x (A.batch l) * ε^57 by field_simp; ring] at hb
  simp only [Finset.mul_sum] at hb
  apply le_trans _ (hb.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ he'.le he.one)))
  rw [← Finset.sum_subset (Finset.erase_subset l (line C i)) (by
    intro j hj hn
    have hjl : j = l := by
      by_contra hne
      exact hn (Finset.mem_erase.mpr ⟨hne,hj⟩)
    simp [mixSet,hjl,into])]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mixSet,ite_eq_right (Finset.ne_of_mem_erase hj),edge_symm]
  exact mul_le_mul_of_nonneg_right
    (h.fee_le he (Finset.inl_mem_disjSum.mpr (Finset.mem_of_mem_erase hj)))
    (mul_nonneg hz (edge_nonneg ..))

theorem Lines.mix_fixed (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (i : I) (x : V) (l : J) :
    (∑ u ∈ B.batch i, fee G ε A i (.inr u : J ⊕ W) *
      (into G x (mixSet G ε A i (.inr u) l) *
        edgeCost F (targets F ε B i (.inr u)) (B.values l))) ≤
      6/width G * into G x (A.batch l) := by
  have hw := width_pos G
  have hz := into_nonneg G x (A.batch l)
  have hh := h'.from_cell he (i := l) Finset.sdiff_subset (h'.price_values he l) i
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hz)
    (by positivity : 0 ≤ 2/width G)
  simp only [Finset.mul_sum] at hb
  apply le_trans _ (hb.trans_eq (by ring))
  refine Finset.sum_le_sum fun u _ => ?_
  rw [targets,edge_given,mixSet]
  exact mul_le_mul (h.full_fee (i := i) (p := .inr u) he (fun hh => hh))
    (mul_le_mul_of_nonneg_right (smaller_into G x (Finset.filter_subset _ _)) (hit_nonneg ..))
    (mul_nonneg (into_nonneg ..) (hit_nonneg ..)) (by positivity)

theorem Lines.mix_value (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (hx : x ∈ A.values i) :
    ∑ p ∈ Slots B C i, mixCost G F ε A B i p x ≤ 280*ε := by
  have hw := width_pos G
  have hh := mul_le_mul_of_nonneg_left (h.toShape.batch_degree h.divided he hx)
    (by positivity : 0 ≤ 70/width G)
  rw [Finset.mul_sum] at hh
  unfold mixCost
  rw [Finset.sum_comm]
  apply le_trans _ (hh.trans_eq (by field_simp; ring))
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Slots,Finset.sum_disjSum]
  exact (add_le_add (h.mix_cells h' he i x l) (h.mix_fixed h' he i x l)).trans_eq (by ring)

theorem Lines.mix_small (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) :
    SmallCost G ε A B C (mixCost G F ε A B) (280*Real.sqrt ε) := by
  refine ⟨fun _ _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (fee_nonneg ..) (mul_nonneg (into_nonneg ..) (edge_nonneg ..)),?_,?_⟩
  · exact fun _ _ hp => (h.mix_position h' he hp).trans
      (by linarith only [he.pos,he.le_sqrt])
  exact fun _ _ hx => (h.mix_value h' he hx).trans (mul_le_mul_of_nonneg_left he.le_sqrt (by norm_num))

end Papers.Paper01.Table
