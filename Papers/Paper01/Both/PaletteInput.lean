module

public import Papers.Paper01.Both.PaletteWidth
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Relabel Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}

variable {Γ : SimpleGraph ↥f.Z} [DecidableRel Γ.Adj]
  {T : Finset (Finset g.Node)} {B : g.Node → ↥f.Z → Prop}

/-- D3 for the actual restrictions. -/
structure Bans (β : ℝ) (f : Frame G ε) (g : Frame F ε) (B : g.Node → ↥f.Z → Prop) : Prop where
  atVertex : ∀ x, ((row B x).card:ℝ) ≤ β * min (Fintype.card ↥f.Z:ℝ) (Fintype.card g.Node:ℝ)
  atColor : ∀ i, ((col B i).card:ℝ) ≤ β * Fintype.card g.Node

omit [Fintype V] in
theorem no_bans (f : Frame G ε) (g : Frame F ε) (hb : 0 ≤ β) :
    Bans β f g (fun _ _ => False) := by
  constructor
  · intro x
    simp only [row,Finset.filter_false,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hb (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro i
  simp only [col,Finset.filter_false,Finset.card_empty,Nat.cast_zero]
  exact mul_nonneg hb (Nat.cast_nonneg _)

/-- Use the small-width alternative on the correct side of the table. -/
theorem Balanced.divided (m : Balanced β f g O t) (h : Board k n ε β f g)
    (hk : k = D G ∨ k = D F)
    (hd : Γ.maxDegree ≤ 2*(D G)^2)
    (ht : T.card ≤ 10*(D G)^2)
    (hv : ∀ x, (T.filter (fun Z => x ∈ Z)).card ≤ 2*D F) :
    Coloring.Divided k t Γ T := by
  rcases hk with rfl|rfl
  · have hc : (10:ℝ) ≤ D G := by
      have hh : 10 ≤ D G := le_trans (by decide) h.range.count
      exact_mod_cast hh
    refine Or.inr ⟨m.top h,by exact_mod_cast hd,?_⟩
    have he : (T.card:ℝ) ≤ 10*(D G:ℝ)^2 := by exact_mod_cast ht
    linarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg (D G:ℝ))]
  refine Or.inl ⟨h.few,fun x => ?_⟩
  have hm := (Nat.cast_le (α := ℝ)).mpr ((hv x).trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  convert hm using 3
  ext Z
  simp

theorem Balanced.problem (m : Balanced β f g O t) (h : Board k n ε β f g)
    (hk : k = D G ∨ k = D F)
    (hd : Γ.maxDegree ≤ 2*(D G)^2)
    (ht : T.card ≤ 10*(D G)^2)
    (hv : ∀ x, (T.filter (fun Z => x ∈ Z)).card ≤ 2*D F)
    (hs : ∀ Z ∈ T, Z.card ≤ D F)
    (hb : Bans β f g B) :
    Problem k (ε^100/4) β g.graph Γ t T B where
  colors := h.colors
  total := m.total
  tests Z hz := (Nat.cast_le.mpr (hs Z hz)).trans h.half
  closed := h.color_degree
  triangles := h.color_edges
  few := m.few
  parity := m.parity
  atVertex := hb.atVertex
  atColor := hb.atColor
  divided := m.divided h hk hd ht hv

end Papers.Paper01.Both
