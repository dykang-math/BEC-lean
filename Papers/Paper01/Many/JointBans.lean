module

public import Papers.Paper01.Many.ColorBans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

open Papers.Shared.Relabel

def jointBan (ξ : ℝ) (f : Frame G ε) (g : Frame F ε) (b : ↥g.Z → Finset f.Node)
    (X : Finset V) (v : ↥f.Z → ℕ) : Point X v → g.Node → Prop
  | .inl _, y => y ∉ allowedUnits ξ g
  | .inr z, y => Both.barred f g b v y z.1

theorem Grid.x_budget (m : Grid k n ε β α ξ f g T b X O v) :
    (X.card:ℝ) ≤ 2*α*rate ε^2*width G*width F := by
  apply (Nat.cast_le.mpr (Finset.card_le_card m.cols.paint.outside)).trans
  apply m.scene.small_outside.trans
  apply (mul_le_mul_of_nonneg_left m.scene.order_le m.scene.range.alpha.le).trans
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ m.scene.range.scale_left.rate_ge
    (n := 2)) (mul_pos m.scene.range.alpha (mul_pos (width_pos G) (width_pos F))).le]

theorem Grid.forbidden_in (m : Grid k n ε β α ξ f g T b X O v) (y : g.Node) :
    ((Finset.univ.filter fun z => jointBan ξ f g b X v z y).card:ℝ) ≤
      (ξ^5)^5*Fintype.card g.Node/4 := by
  let J := row (Both.barred f g b v) y
  have hs : (Finset.univ.filter fun z => jointBan ξ f g b X v z y) ⊆
      (Finset.univ.image Sum.inl) ∪ J.biUnion (seatsOf X v) := by
    rintro (x|⟨i,j⟩) hz
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,mem_row.mpr (Finset.mem_filter.mp hz).2,seat_mem ..⟩)
  have hh := (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card hs).trans (Finset.card_union_le ..))
  rw [Nat.cast_add,Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ,Fintype.card_coe] at hh
  have hc : ((J.biUnion (seatsOf X v)).card:ℝ) ≤ J.card * (2*width G) :=
    cover_size (seatsOf X v) (fun _ hx => Finset.mem_biUnion.mp hx)
      (fun i _ => by rw [seatsOf_card]; exact m.clique_upper i)
  have hc' := hc.trans (mul_le_mul_of_nonneg_right (m.at_unit y)
    (mul_pos (by norm_num) (width_pos G)).le)
  rw [← pow_mul]
  apply hh.trans
  have hp := mul_pos m.scene.range.alpha (mul_pos (pow_pos
    (zero_lt_one.trans_le m.scene.range.scale_left.rate_ge) 2)
    (mul_pos (width_pos G) (width_pos F)))
  linarith only [m.x_budget,hc',hp,m.scene.color_cost]

theorem Grid.forbidden_out (m : Grid k n ε β α ξ f g T b X O v) (z : Point X v) :
    ((Finset.univ.filter fun y => jointBan ξ f g b X v z y).card:ℝ) ≤
      (β^8/2)^5*Fintype.card g.Node/4 := by
  rcases z with x|⟨i,j⟩
  · apply le_trans _ (m.scene.excluded.trans m.scene.side_cost)
    exact Nat.cast_le.mpr (Finset.card_le_card fun _ hy =>
      Finset.mem_compl.mpr (Finset.mem_filter.mp hy).2)
  have hh : ξ^25 ≤ (β^8/2)^5 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (pow_pos m.scene.range.xi _).le
      m.scene.range.zeta 5
  have hp := mul_pos m.scene.range.alpha (mul_pos (pow_pos
    (zero_lt_one.trans_le m.scene.range.scale_left.rate_ge) 2)
    (mul_pos (width_pos G) (width_pos F)))
  have hc := m.scene.color_cost.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  apply le_trans (b := 4*α*rate ε^2*width G*width F)
  · apply le_trans _ (m.at_clique i)
    exact Nat.cast_le.mpr (Finset.card_le_card fun _ hy =>
      mem_col.mpr (Finset.mem_filter.mp hy).2)
  linarith only [hp,hc]

theorem Grid.bans (m : Grid k n ε β α ξ f g T b X O v) :
    ForbiddenBounds (Fintype.card g.Node) (β^8/2) (ξ^5) (jointBan ξ f g b X v) :=
  ⟨m.forbidden_out,m.forbidden_in⟩

end Papers.Paper01.Many
