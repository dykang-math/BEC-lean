module

public import Papers.Paper01.Coloring.ColorSeats

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V W : Type*}

/-- All fixed rectangles between two finite families. -/
def rectangles (X : Finset (Finset V)) (Y : Finset (Finset W)) : Finset (GraphTest V W) :=
  (X ×ˢ Y).image fun p => (p.1,Sum.inl p.2)

theorem mem_rectangles {X : Finset (Finset V)} {Y : Finset (Finset W)}
    {S : Finset V} {Z : Finset W} (hx : S ∈ X) (hy : Z ∈ Y) :
    (S,Sum.inl Z) ∈ rectangles X Y :=
  Finset.mem_image.mpr ⟨(S,Z),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem rectangles_count (X : Finset (Finset V)) (Y : Finset (Finset W)) (x : V) :
    testOccurrences (rectangles X Y) x ≤ (X.filter fun A => x ∈ A).card * Y.card := by
  let f : Finset V × Finset W → GraphTest V W := fun p => (p.1,Sum.inl p.2)
  apply (Finset.card_le_card (t := ((X.filter fun A => x ∈ A) ×ˢ Y).image f) ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_product ..))
  intro p hp
  obtain ⟨h,hx⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨S,Z⟩,hh,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hs,hz⟩ := Finset.mem_product.mp hh
  exact Finset.mem_image.mpr ⟨(S,Z),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hs,by simpa using hx⟩,hz⟩,rfl⟩

/-- Sizes in Z3, separated from the per-vertex occurrence bound. -/
def FitsTest (a b : ℝ) (p : GraphTest V W) :=
  (p.1.card:ℝ) ≤ 2*a ∧ match p.2 with
  | Sum.inl Z => (Z.card:ℝ) ≤ 2*b
  | Sum.inr _ => True

theorem fit_rectangles {X : Finset (Finset V)} {Y : Finset (Finset W)}
    {a b : ℝ} (hx : ∀ S ∈ X, (S.card:ℝ) ≤ 2*a) (hy : ∀ Z ∈ Y, (Z.card:ℝ) ≤ 2*b) :
    ∀ p ∈ rectangles X Y, FitsTest a b p := by
  intro p hp
  obtain ⟨⟨S,Z⟩,hh,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hs,hz⟩ := Finset.mem_product.mp hh
  exact ⟨hx S hs,hy Z hz⟩

end Papers.Paper01.Coloring
