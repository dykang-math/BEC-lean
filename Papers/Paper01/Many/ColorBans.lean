module

public import Papers.Paper01.Many.CostScales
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

theorem heavy_indices (hf : Candidates f γ a) (h : Scale ε γ) (u : f.Node) :
    ((Finset.univ.filter fun i : ↥f.Z => f.heavy u i.val).card:ℝ) ≤ 2 * rate ε := by
  apply le_trans _ (hf.frequency h u)
  exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val
    (fun j hh => Finset.mem_filter.mpr ⟨j.property,(Finset.mem_filter.mp hh).2⟩)
    Subtype.val_injective.injOn)

theorem Columns.marked (c : Columns k α ξ f g T b X) (i : ↥f.Z) :
    (Both.marked f g b i).card ≤ (f.heavyAt i.val).card := by
  have hh (j) (hj : j ∈ Both.marked f g b i) : ∃ u ∈ b j, f.heavy u i.val :=
    (Finset.mem_filter.mp hj).2
  choose u hu he using hh
  rw [← Fintype.card_coe (Both.marked f g b i),← Finset.card_univ]
  exact Finset.card_le_card_of_injOn (fun j => u j.val j.property)
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he _ _⟩)
    (by
      rintro ⟨j,hj⟩ _ ⟨j',hj'⟩ _ ht
      change u j hj = u j' hj' at ht
      exact Subtype.ext (c.paint.unique (show u j' hj' ∈ b j from ht ▸ hu j hj) (hu j' hj')))

theorem Grid.at_clique (m : Grid k n ε β α ξ f g T b X O v) (i : ↥f.Z) :
    ((col (Both.barred f g b v) i).card:ℝ) ≤ 4*α*rate ε^2*width G*width F := by
  have h := m.scene
  have hr := zero_lt_one.trans_le h.range.scale_left.rate_ge
  have hh : ((Both.marked f g b i).card:ℝ) ≤ 2*α*rate ε*width G :=
    (Nat.cast_le.mpr (m.cols.marked i)).trans
      (h.left.per_part h.range.scale_left i.property)
  apply (cover_size (T := Both.marked f g b i) (fun j => g.heavyAt j.val)
    (fun x hx => Finset.mem_biUnion.mp (Both.color_sub f g b v i hx))
    (fun j _ => h.right.per_part h.range.scale_right j.property)).trans
  have hl : 2*ξ^3*rate ε*width F ≤ 2*rate ε*width F := by
    have hw := width_pos F
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_one₀ h.range.xi.le h.range.xi_one (n := 3)) (mul_pos hr hw).le]
  exact (mul_le_mul hh hl (by have := h.range.xi; have := width_pos F; positivity)
    (by have := h.range.alpha; have := width_pos G; positivity)).trans_eq (by ring)

theorem Grid.at_unit (m : Grid k n ε β α ξ f g T b X O v) (x : g.Node) :
    ((row (Both.barred f g b v) x).card:ℝ) ≤ 20*α*rate ε^2*width F := by
  have h := m.scene
  have hr := zero_lt_one.trans_le h.range.scale_left.rate_ge
  have he (j : ↥g.Z) : (((b j).biUnion f.heavyParts).card:ℝ) ≤
      (5*α*width F)*(2*rate ε) :=
    (Blocks.card_biUnion_real (b j) _ (fun y _ =>
      h.left.frequency h.range.scale_left y)).trans
      (mul_le_mul_of_nonneg_right (m.cols.sizes j).2 (by positivity))
  have hv := Finset.card_le_card (Both.vertex_sub f g b v x)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hv
  apply (Nat.cast_le.mpr hv).trans
  apply (Blocks.card_biUnion_real (Finset.univ.filter fun j : ↥g.Z => g.heavy x j.val)
    (fun j => (b j).biUnion f.heavyParts) (fun j _ => he j)).trans
  exact (mul_le_mul_of_nonneg_right (heavy_indices h.right.toCandidates h.range.scale_right x)
    (by have := h.range.alpha; have := width_pos F; positivity)).trans_eq (by ring)

end Papers.Paper01.Many
