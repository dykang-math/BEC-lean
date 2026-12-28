module

public import Papers.Paper01.Bijections.DrawEdgeCost
import Mathlib.Tactic.Ring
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

omit [Fintype I] in
theorem Divided.cut_sum (hd : Divided A) (h : Shape G ε A) (i : I) (D : Finset I)
    (hi : i ∉ D) : ∑ k ∈ D, arcs G (A.part i) (A.part k) ≤ ε^60*width G^2 := by
  rw [disjoint_arcs G _ _ _ hd.distinct]
  apply le_trans _ (h.cut i)
  refine arcs_mono G (Finset.Subset.refl _) ?_
  intro x hx
  obtain ⟨k,hk,hy⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_compl.mpr fun hv => hi (hd.distinct hy hv ▸ hk)

omit [Fintype I] in
theorem Divided.neighbor_sum (hd : Divided A) (h : Shape G ε A) (he : Room ε T)
    (hx : x ∈ A.values i) (D : Finset I) (hi : i ∉ D) :
    ∑ k ∈ D, into G x (A.values k) ≤ 4*ε*width G := by
  have hh : ∀ ⦃k l y⦄, y ∈ A.values k → y ∈ A.values l → k = l :=
    fun _ _ _ hu hv => hd.distinct (mem_values.mp hu).1 (mem_values.mp hv).1
  rw [disjoint_into G x D _ hh]
  apply le_trans _ (h.away hd he hx)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.inter_subset_inter (Finset.Subset.refl _)
  intro y hy
  obtain ⟨k,hk,ht⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_compl.mpr fun hv => hi (hh ht hv ▸ hk)

omit [Fintype I] [Fintype J] in
theorem Divided.hit_sum (hd : Divided A) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (D : Finset I) (U : I → Finset V) (hu : ∀ i ∈ D, U i ⊆ A.part i)
    (ha : 0 ≤ α) (hp : ∀ i ∈ D, priceOf (U i) ≤ α) :
    ∑ i ∈ D, hit G x (U i) ≤ α * width G := by
  have hh (i) (hi : i ∈ D) : hit G x (U i) ≤ α * into G x (A.part i) :=
    mul_le_mul (hp i hi) (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) (hu i hi)))) (into_nonneg ..) ha
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.mul_sum,disjoint_into G x D _ hd.distinct]
  exact mul_le_mul_of_nonneg_left ((into_le_degree G x _).trans (degree_lt_width G x).le) ha

omit [Fintype I] in
theorem Divided.cell_sum (hd : Divided A) (h : Shape G ε A) (he : Room ε T)
    (hi : S ⊆ A.part i) (hp : priceOf S ≤ 4/(ε*width G))
    (D : Finset I) (hn : i ∉ D) (U : I → Finset V) (hu : ∀ k ∈ D, U k ⊆ A.part k)
    (hz : ∀ k ∈ D, priceOf (U k) ≤ 4/(ε*width G)) :
    ∑ k ∈ D, edgeCost G S (U k) ≤ 16*ε^58 := by
  have hw := width_pos G
  have he' := he.pos
  have hh (k) (hk : k ∈ D) :
      edgeCost G S (U k) ≤ 4/(ε*width G) * (4/(ε*width G) * arcs G (A.part i) (A.part k)) :=
    mul_le_mul hp (mul_le_mul (hz k hk) (arcs_mono G hi (hu k hk))
      (arcs_nonneg ..) (by positivity)) (mul_nonneg (priceOf_nonneg _) (arcs_nonneg ..))
      (by positivity)
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hv : 0 ≤ 4/(ε*width G) := by positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd.cut_sum h i D hn) hv)
    hv).trans_eq
  field_simp
  ring

theorem Room.edge_small (h : Room ε T) : 16*ε^58 ≤ 1 := by
  linarith only [h.shrink (by decide : 2 ≤ 58),h.one]

end Papers.Paper01.Table
