module

public import Papers.Shared.GraphTheory.ReducedSystem

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

/-- Vertices in X with assigned part i. -/
def rows {V I : Type} (f : V → I) (X : Finset V) (i : I) :=
  X.filter fun x => f x = i

/-- A cluster assignment for partial embedding with individual allowed
    target sets at the vertices of A. -/
structure Allocation {V W I : Type} (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel G.Adj] (U : I → Finset W) (X A : Finset V) (L : V → Finset W)
    (f : V → I) (c : ℕ) (ε p γ ρ : ℝ) : Prop where
  sub : A ⊆ X
  adjacent : ∀ x ∈ X, ∀ y ∈ X, H.Adj x y → (reduced G U ε p).Adj (f x) (f y)
  room : ∀ x ∈ A, p*c ≤ ((U (f x) ∩ L x).card:ℝ)
  anchors : ∀ i, ((rows f A i).card:ℝ) ≤ γ*c
  load : ∀ i, ((rows f X i).card:ℝ) ≤ (1+ρ)*c

variable {V I : Type} {X Y : Finset V} {f g : V → I} {i : I} {x : V}

theorem mem_rows : x ∈ rows f X i ↔ x ∈ X ∧ f x = i := Finset.mem_filter

theorem rows_mono (h : X ⊆ Y) : rows f X i ⊆ rows f Y i :=
  Finset.filter_subset_filter _ h

theorem rows_congr (h : ∀ x ∈ X, f x = g x) (i : I) : rows f X i = rows g X i := by
  ext x
  rw [mem_rows,mem_rows]
  by_cases hx : x ∈ X
  · rw [h _ hx]
  simp [hx]

theorem rows_total [Fintype I] (X : Finset V) (f : V → I) :
    ∑ i, (rows f X i).card = X.card := by
  unfold rows
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ f]
  simp

end Papers.Shared.Regular
