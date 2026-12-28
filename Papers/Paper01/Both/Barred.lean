module

public import Papers.Paper01.Both.PaletteInput
public import Papers.Paper01.Parts.LightTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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


variable {b₀ : ↥g.Z → Finset f.Node} {d₀ : ↥f.Z → Finset g.Node}
  {S : V → Finset (Finset V)} {T : W → Finset (Finset W)}

/-- Columns in which a unit is heavy for row i. -/
def marked (f : Frame G ε) (g : Frame F ε) (b₀ : ↥g.Z → Finset f.Node) (i : ↥f.Z) :=
  Finset.univ.filter fun j => ∃ y ∈ b₀ j, f.heavy y i.val

def barred (f : Frame G ε) (g : Frame F ε) (b₀ : ↥g.Z → Finset f.Node) (t : ↥f.Z → ℕ)
    (x : g.Node) (i : ↥f.Z) : Prop :=
  0 < t i ∧ ∃ j ∈ marked f g b₀ i, g.heavy x j.val

omit [Fintype W] in
theorem marked_card (p : Split u b₀) (i : ↥f.Z) :
    (marked f g b₀ i).card ≤ (f.heavyAt i.val).card := by
  let A := fun j => (b₀ j ∩ f.heavyAt i.val)
  have hp : ((marked f g b₀ i : Finset _) : Set _).PairwiseDisjoint A := by
    intro j _ j' _ h
    exact Finset.disjoint_left.mpr fun x hx hy => h (p.unique
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
  have hs : (marked f g b₀ i).biUnion A ⊆ f.heavyAt i.val := by
    intro x hx
    obtain ⟨j,_,ha⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp ha).2
  apply le_trans _ (Finset.card_le_card hs)
  rw [Finset.card_biUnion hp]
  have hh : ∑ _j ∈ marked f g b₀ i, 1 ≤ ∑ j ∈ marked f g b₀ i, (A j).card := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨y,hy,he⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr
      ⟨hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩⟩
  simpa using hh

theorem color_sub (f : Frame G ε) (g : Frame F ε) (b₀ : ↥g.Z → Finset f.Node)
    (t : ↥f.Z → ℕ) (i : ↥f.Z) :
    col (barred f g b₀ t) i ⊆ (marked f g b₀ i).biUnion (fun j => g.heavyAt j.val) := by
  intro x hx
  obtain ⟨_,j,hj,he⟩ := mem_col.mp hx
  exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩

theorem vertex_sub (f : Frame G ε) (g : Frame F ε) (b₀ : ↥g.Z → Finset f.Node)
    (t : ↥f.Z → ℕ) (x : g.Node) :
    (row (barred f g b₀ t) x).image Subtype.val ⊆
      (Finset.univ.filter (fun j : ↥g.Z => g.heavy x j.val)).biUnion
        (fun j => (b₀ j).biUnion f.heavyParts) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨_,j,hj,he⟩ := mem_row.mp hi
  obtain ⟨y,hy,hh⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,
    Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨i.property,hh⟩⟩⟩

theorem Board.vertex_cost (h : Board k n ε β f g) (p : Split u b₀)
    (t : ↥f.Z → ℕ) (x : g.Node) :
    ((row (barred f g b₀ t) x).card:ℝ) ≤ 4 * Parts.rate ε ^ 2 * topSize u := by
  let J := Finset.univ.filter (fun j : ↥g.Z => g.heavy x j.val)
  have hj : (J.card:ℝ) ≤ 2 * Parts.rate ε := by
    apply le_trans _ (h.second.frequency h.range.scale x)
    exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val
      (fun j hh => Finset.mem_filter.mpr ⟨j.property,(Finset.mem_filter.mp hh).2⟩)
      Subtype.val_injective.injOn)
  have hr := zero_le_one.trans h.range.scale.rate_ge
  have he (j : ↥g.Z) : (((b₀ j).biUnion f.heavyParts).card:ℝ) ≤
      topSize u * (2*Parts.rate ε) := by
    have hb := Blocks.card_biUnion_real (b₀ j) f.heavyParts
      (fun y _ => h.first.frequency h.range.scale y)
    rw [p.card j] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size_le_top u j))
      (mul_nonneg (by norm_num) hr))
  have hv := Finset.card_le_card (vertex_sub f g b₀ t x)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hv
  apply (Nat.cast_le.mpr hv).trans
  apply (Blocks.card_biUnion_real J _ (fun j _ => he j)).trans
  exact (mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤
    topSize u * (2*Parts.rate ε))).trans_eq (by ring)

omit [Fintype W] in
theorem marked_pos (p : Split u b₀) (hj : j ∈ marked f g b₀ i) : 0 < u j := by
  obtain ⟨y,hy,_⟩ := (Finset.mem_filter.mp hj).2
  rw [← p.card j]
  exact Finset.card_pos.mpr ⟨y,hy⟩

theorem Board.color_cost (h : Board k n ε β f g) (p : Split u b₀)
    (ht : Balanced β g f (Function.swap O) u)
    (ho : Fintype.card f.Node ≤ Fintype.card g.Node) (t : ↥f.Z → ℕ) (i : ↥f.Z) :
    (β^3 * Fintype.card ↥g.Z) * (col (barred f g b₀ t) i).card ≤
      (f.heavyAt i.val).card * (Fintype.card g.Node:ℝ) := by
  have hh (j) (hj : j ∈ marked f g b₀ i) :
      β^3 * Fintype.card ↥g.Z * (g.heavyAt j.val).card ≤ (Fintype.card g.Node:ℝ) := by
    have hm := ht.active j (marked_pos p hj)
    rw [Active,peak,max_eq_left (Nat.cast_le.mpr ho)] at hm
    exact hm
  have hc := (Finset.card_le_card (color_sub f g b₀ t i)).trans Finset.card_biUnion_le
  apply le_trans (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hc)
    (mul_nonneg (pow_pos h.range.beta 3).le h.swap.count_pos.le))
  rw [Nat.cast_sum,Finset.mul_sum]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (marked_card p i)) (Nat.cast_nonneg _)

end Papers.Paper01.Both
