module

public import Papers.Paper01.Many.CoveredTotals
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

def insideParts (f : Frame G ε) := f.Z.biUnion (cluster G ε)

/-- Eligible images of the fixed vertices in Section 8. -/
def good (ξ : ℝ) (g : Frame F ε) :=
  g.free.filter (fun y => into F y (insideParts g) ≤ ξ * width F)

theorem mem_good {y : W} : y ∈ good ξ g ↔ y ∈ g.free ∧ into F y (insideParts g) ≤ ξ * width F :=
  Finset.mem_filter

theorem Scene.inside_sum (h : Scene k n ε β α ξ f g) :
    ∑ y ∈ insideParts g, vertexDeficit F y ≤ 2*ξ^3*n := by
  have h₀ := h.right.centers.decomposition h.range.scale_right
  have hd : (g.Z : Set W).PairwiseDisjoint (cluster F ε) := h₀.disjoint
  have hs (z) (hz : z ∈ g.Z) :
      ∑ y ∈ cluster F ε z, vertexDeficit F y ≤ ξ^3*width F :=
    (h₀.parts z hz).total.trans
      ((h.range.scale_right.four (h.right.centers.low hz)).trans
        (mul_le_mul_of_nonneg_right h.range.right_limit.1 (width_pos F).le))
  rw [insideParts,Finset.sum_biUnion hd]
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc := h.right.center_count h.range.scale_right
  rw [h.card'] at hc
  linarith only [mul_le_mul_of_nonneg_left hc (pow_pos h.range.xi 3).le]

theorem Scene.outside_arcs (h : Scene k n ε β α ξ f g) :
    arcs F g.free (insideParts g) ≤ 2*ξ^3*n*width F := by
  have hd : (g.Z : Set W).PairwiseDisjoint (cluster F ε) :=
    (h.right.centers.decomposition h.range.scale_right).disjoint
  rw [arcs_symm,arcs,insideParts,Finset.sum_biUnion hd]
  have hs (z) (hz : z ∈ g.Z) : arcs F (cluster F ε z) g.free ≤ ξ^3 * width F^2 := by
    apply le_trans _ (h.right.cut z hz)
    apply arcs_mono F (Finset.Subset.refl _)
    exact fun x hx => Finset.mem_compl.mpr (mem_outside.mp hx z hz)
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc := h.right.center_count h.range.scale_right
  rw [h.card'] at hc
  linarith only [mul_le_mul_of_nonneg_left hc
    (mul_pos (pow_pos h.range.xi 3) (width_pos F)).le]

theorem Scene.bad_count (h : Scene k n ε β α ξ f g) :
    ((g.free \ good ξ g).card:ℝ) ≤ 2*ξ^2*n := by
  have ha (y) (hy : y ∈ g.free \ good ξ g) : ξ*width F ≤ into F y (insideParts g) := by
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hy
    exact le_of_not_ge (fun he => hn (mem_good.mpr ⟨hm,he⟩))
  have hl := Finset.sum_le_sum ha
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  have ht := hl.trans ((arcs_mono F Finset.sdiff_subset
    (Finset.Subset.refl _)).trans h.outside_arcs)
  apply le_of_mul_le_mul_right _ (mul_pos h.range.xi (width_pos F))
  linarith only [ht]

theorem Scene.good_sum (h : Scene k n ε β α ξ f g) :
    2*β^8*n ≤ ∑ y ∈ good ξ g, vertexDeficit F y := by
  have hh := Finset.sum_le_sum (s := g.free \ good ξ g) (fun y _ => (vertexDeficit_mem F y).2)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have ht := Finset.sum_add_sum_compl (insideParts g) (vertexDeficit F)
  rw [deficit_total,h.card'] at ht
  change _ + ∑ y ∈ g.free, vertexDeficit F y = _ at ht
  rw [← Finset.sum_sdiff (show good ξ g ⊆ g.free from Finset.filter_subset ..)] at ht
  have hy : 2*ξ^2+2*ξ^3 ≤ β^8 := by
    linarith only [h.range.middle_sep (by decide : 8 ≤ 100),h.range.xi,
      pow_le_of_le_one h.range.xi.le h.range.xi_one (by decide : 2 ≠ 0),
      pow_le_of_le_one h.range.xi.le h.range.xi_one (by decide : 3 ≠ 0)]
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith only [ht,h.inside_sum,h.bad_count,hh,mul_le_mul_of_nonneg_right h.high hn,
    mul_le_mul_of_nonneg_right hy hn]

theorem Scene.good_card (h : Scene k n ε β α ξ f g) :
    2*β^8*n ≤ ((good ξ g).card:ℝ) := by
  have ht := Finset.sum_le_sum (s := good ξ g) (fun y _ => (vertexDeficit_mem F y).2)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  exact h.good_sum.trans ht

theorem Scene.many_free (h : Scene k n ε β α ξ f g) :
    2*β^8*n ≤ (g.free.card:ℝ) :=
  h.good_card.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..)))

end Papers.Paper01.Many
