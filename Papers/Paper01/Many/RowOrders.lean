module

public import Papers.Paper01.Many.ColumnOpen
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

/-- Open cells and clique orders before the simultaneous packing. -/
structure Grid (k n : ℕ) (ε β α ξ : ℝ) {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : SimpleGraph W} [DecidableRel F.Adj] (f : Frame G ε) (g : Frame F ε)
    (T : V → Finset (Finset V)) (b : ↥g.Z → Finset f.Node) (X : Finset V)
    (O : ↥f.Z → ↥g.Z → Prop) (v : ↥f.Z → ℕ) : Prop where
  scene : Scene k n ε β α ξ f g
  cols : Columns k α ξ f g T b X
  order : Ordered f T
  rows : ∀ i, (line O i).card + v i + (chosen f b i).card = (cluster G ε i.val).card
  columns : ∀ j, (line (Function.swap O) j).card + (b j).card + (g.M j.val).card =
    (cluster F ε j.val).card
  near : ∀ i i', (line O i).card ≤ (line O i').card + 1

theorem Scene.gap_room (h : Scene k n ε β α ξ f g) :
    10000*α*width G ≤ gap f g := by
  have ht : 10000*α ≤ β^8/2 := by
    linarith only [h.range.middle_sep (by decide : 8 ≤ 100),h.range.alpha_xi,h.range.alpha]
  linarith only [h.gap_lo,mul_le_mul_of_nonneg_right ht (width_pos G).le]

theorem Scene.row_bound (h : Scene k n ε β α ξ f g)
    (O : ↥f.Z → ↥g.Z → Prop) (b : ↥g.Z → Finset f.Node) (i : ↥f.Z) :
    gap f g + ((line O i).card:ℝ) + (chosen f b i).card ≤
      ((cluster G ε i.val).card:ℝ) + α*width G := by
  have hh := Finset.card_le_univ (line O i)
  rw [Fintype.card_coe] at hh
  rw [h.gap_eq]
  have he := (adjusted h.left i (chosen_le h.left.toCandidates h.range.scale_left b i)).2.1
  linarith only [he,Nat.cast_le (α := ℝ) |>.mpr hh]

theorem Scene.make_grid (h : Scene k n ε β α ξ f g) (u : Columns k α ξ f g T b X)
    (ho : Ordered f T) : ∃ O v, Grid k n ε β α ξ f g T b X O v := by
  obtain ⟨O,hc,hr⟩ := u.open_cells h
  let v := fun i : ↥f.Z => (cluster G ε i.val).card -
    ((line O i).card + (chosen f b i).card)
  refine ⟨O,v,h,u,ho,?_,hc,hr⟩
  intro i
  have ht : (line O i).card + (chosen f b i).card ≤ (cluster G ε i.val).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith only [h.row_bound O b i,h.gap_room,mul_pos h.range.alpha (width_pos G)]
  unfold v
  omega

theorem Grid.clique_lower (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (gap f g:ℝ) - α*width G ≤ v i := by
  have he := congrArg (fun a : ℕ => (a:ℝ)) (m.rows i)
  push_cast at he
  linarith only [he,m.scene.row_bound O b i]

theorem Grid.clique_pos (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    0 < v i := by
  apply (Nat.cast_pos (α := ℝ)).mp
  linarith only [m.clique_lower i,m.scene.gap_room,mul_pos m.scene.range.alpha (width_pos G)]

theorem Grid.close (m : Grid k n ε β α ξ f g T b X O v) (i j : ↥f.Z) :
    (v i:ℝ) ≤ v j + (2*α*width G + 1) := by
  have he (i) := congrArg (fun a : ℕ => (a:ℝ)) (m.rows i)
  have hi := he i
  have hj := he j
  have hh := (Nat.cast_le (α := ℝ)).mpr (m.near j i)
  push_cast at hi hj hh
  have hl := (adjusted m.scene.left j
    (chosen_le m.scene.left.toCandidates m.scene.range.scale_left b j)).2.1
  linarith only [hl,hi,hj,hh,(abs_le.mp (m.scene.left.size _ i.property)).2,
    Nat.cast_nonneg (α := ℝ) (chosen f b i).card]

theorem Grid.clique_upper (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    (v i:ℝ) ≤ 2*width G := by
  have hh := m.rows i
  have ht : v i ≤ (cluster G ε i.val).card := by omega
  exact (Nat.cast_le.mpr ht).trans (Nat.cast_le.mpr
    (m.scene.left.cluster_upper m.scene.range.scale_left i.property) |>.trans_eq (by
      rw [Nat.cast_mul,Nat.cast_ofNat];rfl))

end Papers.Paper01.Many
