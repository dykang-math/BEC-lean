module

public import Papers.Paper01.Many.PartialTotals
public import Papers.Shared.Combinatorics.EqualRows
public import Papers.Paper01.Both.RoundedBoard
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

variable {J : Type*} [Fintype J] {c : J → Finset f.Node}

theorem adjusted (hf : Surplus f γ a) (i : ↥f.Z) {p : ℕ}
    (hp : p ≤ (f.M i.val).card) :
    p ≤ (cluster G ε i.val).card ∧
    (1-a)*width G + p ≤ ((cluster G ε i.val).card:ℝ) ∧
    ((cluster G ε i.val).card:ℝ) ≤ (1+a)*width G := by
  have he := hf.exact_count i.val i.property
  have hs := abs_le.mp (hf.size i.val i.property)
  refine ⟨by omega,?_,by linarith only [hs.2]⟩
  rcases le_total (cluster G ε i.val).card (D G) with ht|ht
  · rw [show p = 0 by omega,Nat.cast_zero]
    linarith only [hs.1]
  have hy : width G + (p:ℝ) ≤ ((cluster G ε i.val).card:ℝ) := by
    rw [width,← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)
  linarith only [hy,mul_nonneg hf.nonneg (width_pos G).le]

theorem chosen_le (hf : Candidates f γ a) (h : Scale ε γ) (c : J → Finset f.Node)
    (i : ↥f.Z) : (chosen f c i).card ≤ (f.M i.val).card :=
  (Finset.card_le_card Finset.inter_subset_left).trans (hf.image_cluster h i.property)

def columnNeed (f : Frame G ε) (g : Frame F ε) (b : ↥g.Z → Finset f.Node) (j : ↥g.Z) :=
  (cluster F ε j.val).card - ((g.M j.val).card + (b j).card)

theorem Columns.column_ledger (u : Columns k α ξ f g T b X) (h : Scene k n ε β α ξ f g)
    (j : ↥g.Z) :
    columnNeed f g b j + (b j).card + (g.M j.val).card = (cluster F ε j.val).card := by
  have hh : 5*α ≤ 1-ξ^3 := by
    linarith only [h.range.alpha_small,h.range.xi_small,
      pow_le_of_le_one h.range.xi.le h.range.xi_one (by decide : 3 ≠ 0)]
  have he := ((u.sizes j).2.trans (mul_le_mul_of_nonneg_right hh (width_pos F).le))
  have hy := (adjusted h.right j le_rfl).2.1
  have ht : (g.M j.val).card + (b j).card ≤ (cluster F ε j.val).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith only [he,hy]
  unfold columnNeed
  omega

theorem Columns.column_fits (u : Columns k α ξ f g T b X) (j : ↥g.Z)
    (hg : g.fits) : columnNeed f g b j ≤ Fintype.card ↥f.Z := by
  have hm := (u.sizes j).1
  have he := hg j
  rw [columnNeed,Fintype.card_coe]
  omega

theorem line_count {I J : Type*} [Fintype I] [Fintype J] (O : I → J → Prop) :
    ∑ i, (line O i).card = ∑ j, (line (Function.swap O) j).card := by
  simp only [line,Finset.card_filter,Function.swap]
  exact Finset.sum_comm

theorem Columns.open_cells (u : Columns k α ξ f g T b X) (h : Scene k n ε β α ξ f g) :
    ∃ O : ↥f.Z → ↥g.Z → Prop,
      (∀ j, (line (Function.swap O) j).card + (b j).card + (g.M j.val).card =
        (cluster F ε j.val).card) ∧
      ∀ i i', (line O i).card ≤ (line O i').card + 1 := by
  have hp : 0 < Fintype.card ↥f.Z := by rw [Fintype.card_coe]; exact h.rows_pos
  obtain ⟨B,hc,hr⟩ := Papers.Shared.Rounding.equal_rows hp (columnNeed f g b)
    (fun j => u.column_fits j h.right.fits)
  refine ⟨fun i j => (i,j) ∈ B,fun j => ?_,fun i i' => ?_⟩
  · rw [Both.col_line,hc]
    exact u.column_ledger h j
  rw [Both.row_line,Both.row_line]
  exact hr i i'

end Papers.Paper01.Many
