module

public import Papers.Paper01.Many.OccurrenceBudget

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

variable {U : W → Finset (Finset W)}
open Coloring


variable {i j : ↥f.Z} {S : Finset (Point X v)} {x : Point X v} {p : GraphTest (Point X v) g.Node}
variable {l : ↥g.Z} {Z : Finset g.Node}

open Papers.Shared Filter

/-- All tests and both packing assertions refer to the same equivalence. -/
structure Choice (k n : ℕ) (ε β α ξ : ℝ) {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : SimpleGraph W} [DecidableRel F.Adj] (f : Frame G ε) (g : Frame F ε)
    (T : V → Finset (Finset V)) (U : W → Finset (Finset W))
    (b : ↥g.Z → Finset f.Node) (X : Finset V) (O : ↥f.Z → ↥g.Z → Prop)
    (v : ↥f.Z → ℕ) (e : Point X v ≃ g.Node) : Prop extends Grid k n ε β α ξ f g T b X O v where
  sorted : Ordered g U
  packing : IsPacking (joint G X v) g.graph e
  allowed : ∀ z, ¬jointBan ξ f g b X v z (e z)
  extra : IsPacking (addListedEdges (joint G X v) (extraFans f X v)) g.graph e
  globalTest : ∀ i, ∀ S ∈ sources f T X v i, ∀ Z ∈ g.tests U,
    (rectangleHits e S Z:ℝ) ≤ level k
  localTest : ∀ l : ↥g.Z, ∀ y ∈ f.lift (b l), ∀ Z ∈ g.localTests U l.val,
    (rectangleHits e (view G X v y) Z:ℝ) ≤ level k
  linked : ∀ i, ∀ j ∈ nearRows f i, ∀ S ∈ sources f T X v i, ∀ z ∈ incident f T X v j,
    (rectangleHits e S (g.graph.neighborFinset (e z)):ℝ) ≤ level k

theorem Grid.extract (m : Grid k n ε β α ξ f g T b X O v) (hu : Ordered g U)
    (hp : ConstrainedPacking k (joint G X v) g.graph (jointBan ξ f g b X v)
      (direct f g T U X v b) (.inl (extraFans f X v))) :
    ∃ e, Choice k n ε β α ξ f g T U b X O v e := by
  obtain ⟨e,he,hb,ha,ht⟩ := hp
  refine ⟨e,m,hu,he,hb,ha,?_,?_,?_⟩
  · intro i S hs Z hz
    apply ht (S,Sum.inl Z)
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_rectangles (mem_allSources.mpr ⟨i,hs⟩) hz))
  · intro l y hy Z hz
    apply ht (view G X v y,Sum.inl Z)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨l,Finset.mem_univ _,mem_rectangles (Finset.mem_image_of_mem _ hy) hz⟩))
  intro i j hj S hs z hz
  apply ht (S,Sum.inr z)
  exact Finset.mem_union_right _ (mem_dynamic.mpr
    ⟨i,j,hj,mem_marks.mpr ⟨hs,z,hz,rfl⟩⟩)

/-- Uniform in the order, both graphs, and both systems of consecutive batches. -/
theorem choose_joint :
    ∀ᶠ k : ℕ in atTop, ∀ {V W : Type} [Fintype V] [Fintype W]
      {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
      {n : ℕ} {f : Frame G (structuralEpsilon k)} {g : Frame F (structuralEpsilon k)}
      {T : V → Finset (Finset V)} {U : W → Finset (Finset W)} {X : Finset V}
      {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ},
      Grid k n (structuralEpsilon k) (psi k) (decay 4 k) (decay 3 k) f g T b X O v →
      Ordered g U → ∃ e, Choice k n (structuralEpsilon k) (psi k) (decay 4 k) (decay 3 k)
        f g T U b X O v e := by
  filter_upwards [joint_packing] with k h
  intro V W _ _ G _ F _ n f g T U X b O v m hu
  exact m.extract hu (h m _ _ reversed (m.direct_z3 hu) (m.back_z3 hu))

end Papers.Paper01.Many
