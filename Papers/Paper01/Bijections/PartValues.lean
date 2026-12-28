module

public import Papers.Paper01.Bijections.TableScale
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

omit [Fintype I] in
/-- Sum of degrees into a family of disjoint vertex sets. -/
theorem disjoint_into (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset I)
    (f : I → Finset V) (hd : ∀ ⦃i j v⦄, v ∈ f i → v ∈ f j → i = j) :
    ∑ i ∈ S, into G x (f i) = into G x (S.biUnion f) := by
  have hh : (↑S : Set I).PairwiseDisjoint f := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ hv hw => hne (hd hv hw)
  simp only [into_sum,Finset.sum_biUnion hh]

omit [Fintype I] in
theorem disjoint_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (S : Finset I)
    (f : I → Finset V) (hd : ∀ ⦃i j v⦄, v ∈ f i → v ∈ f j → i = j) :
    ∑ i ∈ S, arcs G Y (f i) = arcs G Y (S.biUnion f) := by
  unfold arcs
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => disjoint_into G x S f hd

omit [Fintype I] in
theorem Shape.part_upper (h : Shape G ε A) (he : Room ε T) (i) :
    ((A.part i).card:ℝ) ≤ 2*width G := by
  have ht := pow_le_one₀ he.pos.le he.one (n := 60)
  linarith only [(abs_le.mp (h.size i)).2,mul_le_mul_of_nonneg_right ht (width_pos G).le]

omit [Fintype I] in
theorem Shape.values_lower (h : Shape G ε A) (hd : Divided A) (i) :
    (1-3*ε^60)*width G ≤ ((A.values i).card:ℝ) := by
  have hr := congrArg (Nat.cast : ℕ → ℝ) (hd.remaining i)
  push_cast at hr
  linarith only [hr,(abs_le.mp (h.size i)).1,h.pair_count i]

omit [Fintype I] in
theorem Lines.many (h : Lines G F ε T A B C) (he : Room ε T) (i) :
    width G/2 ≤ ((A.values i).card:ℝ) := by
  refine le_trans ?_ (h.toShape.values_lower h.divided i)
  rw [div_eq_mul_one_div,mul_comm (width G)]
  exact mul_le_mul_of_nonneg_right (by linarith only [he.shrink (by decide : 2 ≤ 60),he.one])
    (width_pos G).le

omit [Fintype I] in
theorem Lines.positions (h : Lines G F ε T A B C) (he : Room ε T) (i) :
    ((Slots B C i).card:ℝ) ≤ 2*width G := by
  rw [h.count i]
  exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans
    (h.part_upper he i)

omit [Fintype I] in
theorem Shape.leaves (h : Shape G ε A) (hx : x ∈ A.part i) :
    into G x (A.part i)ᶜ ≤ 3*ε*width G := by
  linarith only [h.internal i x hx,into_split G x (A.part i),degree_lt_width G x]

omit [Fintype I] in
theorem Shape.away (h : Shape G ε A) (hd : Divided A) (he : Room ε T) (hx : x ∈ A.values i) :
    into G x (A.values i)ᶜ ≤ 4*ε*width G := by
  have hh := into_loss G x (A.part i) (A.values i)
  have hc := Finset.card_sdiff_add_card_eq_card
    (show A.values i ⊆ A.part i from Finset.sdiff_subset)
  have hr : ↑(A.part i \ A.values i).card = (2:ℝ)*(A.sent i).card := by
    exact_mod_cast (show (A.part i \ A.values i).card = 2*(A.sent i).card by
      have := hd.remaining i
      omega)
  rw [hr] at hh
  linarith only [hh,h.internal i x (mem_values.mp hx).1,
    into_split G x (A.values i),degree_lt_width G x,h.pair_count i,
    mul_le_mul_of_nonneg_right (he.shrink (by decide : 2 ≤ 60)) (width_pos G).le,
    mul_pos he.pos (width_pos G)]

omit [Fintype I] in
theorem Shape.batch_degree (h : Shape G ε A) (hd : Divided A) (he : Room ε T)
    (hx : x ∈ A.values i) : ∑ j, into G x (A.batch j) ≤ 4*ε*width G := by
  rw [disjoint_into G x _ _ hd.unique]
  apply le_trans _ (h.away hd he hx)
  refine Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
    (Finset.Subset.refl _) ?_))
  exact fun _ hz => Finset.mem_compl.mpr fun hv => (Finset.mem_sdiff.mp hv).2 hz

end Papers.Paper01.Table
