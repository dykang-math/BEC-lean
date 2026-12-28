module

public import Papers.Paper01.Many.ManyCounts
public import Papers.Paper01.Parts.UnitBounds
public import Papers.Paper01.DeficitBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


/-- Singleton units available as images of uncolored vertices. -/
def goodNode (ξ : ℝ) (g : Frame F ε) : ↥(good ξ g) ↪ g.Node where
  toFun y := g.single y.val (mem_good.mp y.property).1
  inj' := by
    intro y z he
    apply Subtype.ext
    have hh : ({y.val} : Finset W) = {z.val} := congrArg Subtype.val he
    simpa using hh

def allowedUnits (ξ : ℝ) (g : Frame F ε) : Finset g.Node :=
  Finset.univ.map (goodNode ξ g)

theorem Scene.excluded (h : Scene k n ε β α ξ f g) :
    (((allowedUnits ξ g)ᶜ).card:ℝ) ≤ 4*ξ^2*n := by
  have he := Finset.card_le_univ (allowedUnits ξ g)
  rw [Finset.card_compl,Nat.cast_sub he,allowedUnits,Finset.card_map,Finset.card_univ,
    Fintype.card_coe (good ξ g)]
  have hu := h.bad_count
  have hs : good ξ g ⊆ g.free := Finset.filter_subset ..
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)] at hu
  linarith only [hu,h.pair_budget,mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h.range.xi.le h.range.xi_one (by decide : 2 ≤ 3))
      (Nat.cast_nonneg (α := ℝ) n)]

theorem Scene.unit_deficit (h : Scene k n ε β α ξ f g) :
    β^8*n*width F^2 ≤ ∑ u : g.Node, (width F^2 - t g.graph u) := by
  have b := h.right.unit_bounds h.range.scale_right
  have ha (y : ↥(good ξ g)) :
      vertexDeficit F y.val * width F ^ 2 / 2 ≤ width F^2 - t g.graph (goodNode ξ g y) := by
    rw [vertex_identity]
    exact b.deficit y.val (mem_good.mp y.property).1
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun y _ => ha y)
  simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_coe_sort] at ht
  apply le_trans (b := ∑ u ∈ allowedUnits ξ g, (width F^2 - t g.graph u))
  · rw [allowedUnits,Finset.sum_map]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h.good_sum (sq_nonneg (width F))]) ht
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro u _ _
  linarith only [b.edges u,mul_nonneg (pow_pos h.range.xi 4).le (sq_nonneg (width F))]

theorem Scene.unit_average (h : Scene k n ε β α ξ f g) :
    averageT g.graph ≤ (1-β^8)*width F^2 := by
  have ht := h.unit_deficit
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ← order_mul_averageT _ rfl h.units_pos] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h.units_pos)
  linarith only [ht,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.units_right)
    (mul_nonneg (pow_pos h.range.beta 8).le (sq_nonneg (width F)))]

theorem Scene.units_gap_hi (h : Scene k n ε β α ξ f g) :
    (Fintype.card g.Node:ℝ) ≤ gap f g * width F + 3*ξ^3*width G*width F := by
  have hc := covered h.right.toCandidates h.range.scale_right
  rw [h.card'] at hc
  rw [h.gap_eq]
  have hm : (g.Z.card:ℝ) ≤ width G := Nat.cast_le.mpr h.columns_lt.le
  have ht : α ≤ ξ^3 := by
    linarith only [h.range.low,h.range.alpha,
      pow_le_pow_of_le_one h.range.xi.le h.range.xi_one (by decide : 3 ≤ 30000)]
  linarith only [hc,pair_total h.right.toCandidates h.range.scale_right,h.order_hi,
    mul_le_mul_of_nonneg_right ht (mul_pos (width_pos G) (width_pos F)).le,
    mul_le_mul_of_nonneg_right hm (mul_pos (pow_pos h.range.xi 3) (width_pos F)).le]

end Papers.Paper01.Many
