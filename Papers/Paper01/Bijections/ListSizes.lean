module

public import Papers.Paper01.Bijections.TableLists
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

theorem sees_le (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (Y : Finset V) :
    flag (sees G Y x) ≤ into G x Y := by
  by_cases hx : sees G Y x
  · obtain ⟨y,hy,he⟩ := hx
    have hh : sees G Y x := ⟨y,hy,he⟩
    rw [flag,ite_eq_left hh,into,Nat.one_le_cast]
    exact Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset ..).mpr he,hy⟩⟩
  rw [flag,ite_eq_right hx]
  exact into_nonneg ..

omit [Fintype I] in
theorem blockedValues_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Side V I J) (i : I) (j : J) :
    ((blockedValues G A i j).card:ℝ) ≤ arcs G (A.batch j) (A.part i) := by
  rw [blockedValues,← Finset.sum_boole,arcs_symm]
  exact (Finset.sum_le_sum (f := fun x => flag (sees G (A.batch j) x))
    (fun x _ => sees_le G x (A.batch j))).trans
      (arcs_mono G Finset.sdiff_subset (Finset.Subset.refl _))

omit [Fintype I] [Fintype J] in
theorem batch_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (i : I) (j : J) :
    arcs G (A.batch j) (A.part i) = arcs G (markedSet G ε A i j) (A.part i) +
      arcs G (lights G ε A i j) (A.part i) := by
  simp only [arcs,markedSet,lights,← not_lt]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

omit [Fintype I] in
theorem Lines.heavy_loss (h : Lines G F ε T A B C) (he : Room ε T) (hc : C i j) :
    arcs G (markedSet G ε A i j) (A.part i) ≤ (1-ε/3)*width G := by
  let H := markedSet G ε A i j
  have ho (x) (hx : x ∈ H) : x ∉ A.part i :=
    fun hv => h.vacant i j hc ⟨x,Finset.mem_inter.mpr ⟨hv,(Finset.mem_filter.mp hx).1⟩⟩
  by_cases hp : H.card = 2
  · obtain ⟨k,hk⟩ := h.paired i j hp
    have hn : i ≠ k := by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
      exact fun hik => ho x hx (hik.symm ▸ hk hx)
    have hs : A.part i ⊆ (A.part k)ᶜ := fun _ hx =>
      Finset.mem_compl.mpr fun hy => hn (h.divided.distinct hx hy)
    have hl (x) (hx : x ∈ H) : into G x (A.part i) ≤ 3*ε*width G :=
      (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl _) hs))).trans (h.leaves (hk hx))
    apply (Finset.sum_le_sum hl).trans
    rw [Finset.sum_const,nsmul_eq_mul,hp,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [he.small]) (width_pos G).le
  have hh : (H.card:ℝ) ≤ 1 := by
    have hf : H.card ≤ 2 := h.few i j
    exact Nat.cast_le_one.mpr (by omega)
  apply (Finset.sum_le_sum (s := H) (fun x hx => h.external i x (ho x hx))).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg (by linarith only [he.one]) (width_pos G).le) hh

omit [Fintype I] in
theorem Lines.list_size (h : Lines G F ε T A B C) (he : Room ε T) (hp : p ∈ Slots B C i) :
    ε*width G/4 ≤ ((choices G ε A i p).card:ℝ) := by
  have hw := (width_pos G).le
  by_cases hm : Marked G ε A i p
  · cases p with
    | inr y => exact (show False from hm).elim
    | inl j =>
      have hc := mem_line.mp (Finset.inl_mem_disjSum.mp hp)
      have hb := blockedValues_le G A i j
      rw [batch_arcs G ε] at hb
      have ha := Finset.card_sdiff_add_card_eq_card
        (show blockedValues G A i j ⊆ A.values i from Finset.filter_subset _ _)
      have hn := congrArg (Nat.cast : ℕ → ℝ) ha
      rw [Nat.cast_add] at hn
      rw [at_marked hm]
      linarith only [hn,hb,h.values_lower h.divided i,h.light i j,h.heavy_loss he hc,
        mul_le_mul_of_nonneg_right (he.shrink (by decide : 2 ≤ 3)) hw,
        mul_le_mul_of_nonneg_right (he.shrink (by decide : 2 ≤ 60)) hw,mul_pos he.pos (width_pos G)]
  rw [unrestricted hm]
  linarith only [h.many he i,mul_le_mul_of_nonneg_right he.one hw,hw]

omit [Fintype I] in
theorem Lines.list_loss (h : Lines G F ε T A B C) (he : Room ε T)
    (hw : Wide ε G) (hp : p ∈ Slots B C i) :
    2*((markedColumns G ε A C i).card+4) ≤ (choices G ε A i p).card := by
  have hl := (h.marks he i).trans
    (mul_le_mul_of_nonneg_right (he.shrink (by decide : 2 ≤ 45)) (width_pos G).le)
  suffices (2:ℝ)*(((markedColumns G ε A C i).card:ℝ)+4) ≤ (choices G ε A i p).card by
    exact_mod_cast this
  unfold Wide at hw
  linarith only [h.list_size he hp,hl,hw]

end Papers.Paper01.Table
