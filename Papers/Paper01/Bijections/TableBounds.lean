module

public import Papers.Paper01.Bijections.TableCounts

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

def markedSet (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (i : I) (j : J) :=
  (A.batch j).filter fun x => ε^15*width G < into G x (A.part i)

def lights (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (i : I) (j : J) :=
  (A.batch j).filter fun x => into G x (A.part i) ≤ ε^15*width G

def Separate (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) [DecidableRel F.Adj]
    (ε : ℝ) (A : Side V I J) (B : Side W J I) :=
  ∀ i j, (markedSet G ε A i j).Nonempty → ¬ (markedSet F ε B j i).Nonempty

def Touch (G : SimpleGraph V) (U L : Finset V) := ∃ x ∈ U, ∃ y ∈ L, G.Adj x y

/-- The light-edge and adjacent-class conditions in one orientation. -/
structure Limits (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε T : ℝ) (A : Side V I J) (B : Side W J I) : Prop where
  light : ∀ i j, arcs G (lights G ε A i j) (A.part i) ≤ ε^3*width G
  across : ∀ i i', i ≠ i' → Touch G (A.part i) (A.part i') →
    ∀ y ∈ B.batch i, into F y (B.batch i') ≤ 2*T

def hits (R : V → W → Prop) (x : V) (Y : Finset W) :=
  ∑ y ∈ Y, flag (R x y)

def incidence (R : V → W → Prop) (X : Finset V) (Y : Finset W) :=
  ∑ x ∈ X, hits R x Y

def TwoSided (R : V → W → Prop) (X : Finset V) (Y : Finset W) (d : ℝ) :=
  (∀ x ∈ X, hits R x Y ≤ d) ∧ (∀ y ∈ Y, hits (Function.swap R) y X ≤ d)

/-- Both degrees in every fixed-assignment rectangle are bounded. -/
structure FixedBounds (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (R : V → W → Prop) :
    Prop where
  rows : ∀ i, TwoSided R (A.part i) (B.batch i) (Real.sqrt ε * width G)
  cols : ∀ j, TwoSided R (A.batch j) (B.part j) (Real.sqrt ε * width F)
  batches : ∀ j, ((A.batch j).card:ℝ) ≤ ε^30 * width F
  mass : ∀ i j, incidence R (A.part i) (B.part j) ≤ ε^10 * width G * width F
  fixed : ∀ y ∈ B.fixed, into F y (Finset.univ.biUnion B.part) ≤ ε^10 * width F

/-- Bounds in the original parts, used before and after cancellation. -/
structure Shape (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J) : Prop where
  size : ∀ i, |((A.part i).card:ℝ) - width G| ≤ ε^60 * width G
  cut : ∀ i, boundary G (A.part i) ≤ ε^60 * width G^2
  pair_count : ∀ i, ((A.sent i).card:ℝ) ≤ ε^60 * width G
  internal : ∀ i x, x ∈ A.part i → (1-3*ε)*width G ≤ into G x (A.part i)
  external : ∀ i x, x ∉ A.part i → into G x (A.part i) ≤ (1-ε/3)*width G
  free : ∀ j, G.IsIndepSet (A.batch j)
  few : ∀ i j, (markedSet G ε A i j).card ≤ 2
  paired : ∀ i j, (markedSet G ε A i j).card = 2 →
    ∃ k, markedSet G ε A i j ⊆ A.part k

/-- Data with no pair left in a cell requiring two random positions. -/
structure Lines (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε T : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :
    Prop extends Prepared A B C, Shape G ε A, Limits G F ε T A B where
  separate : Separate G F ε A B

omit [Fintype I] [Fintype J] in
theorem Separate.flip (h : Separate G F ε A B) : Separate F G ε B A :=
  fun i j hu hv => h j i hv hu

omit [Fintype I] [Fintype J] in
theorem marked_sub {A' : Side V I J} (hp : A'.part = A.part) (hb : ∀ j, A'.batch j ⊆ A.batch j)
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (i : I) (j : J) :
    markedSet G ε A' i j ⊆ markedSet G ε A i j := by
  rw [markedSet,hp]
  exact Finset.filter_subset_filter _ (hb j)

omit [Fintype V] [Fintype W] in
theorem hits_mono (R : V → W → Prop) (x : V) {U Y : Finset W} (h : U ⊆ Y) :
    hits R x U ≤ hits R x Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => flag_nonneg _

theorem FixedBounds.trim {R : V → W → Prop} (h : FixedBounds G F ε A B R) (O : I → J → Prop) :
    FixedBounds G F ε (A.trim O) (B.trim (Function.swap O)) R := by
  refine ⟨fun i => ⟨fun x hx => ?_,fun y hy => ?_⟩,fun j => ⟨fun x hx => ?_,fun y hy => ?_⟩,
    fun j => ?_,h.mass,h.fixed⟩
  · exact (hits_mono R x (B.trim_sub _ i)).trans ((h.rows i).1 x hx)
  · exact (h.rows i).2 y (B.trim_sub _ i hy)
  · exact (h.cols j).1 x (A.trim_sub O j hx)
  · exact (hits_mono _ y (A.trim_sub O j)).trans ((h.cols j).2 y hy)
  exact (Nat.cast_le.mpr (Finset.card_le_card (A.trim_sub O j))).trans (h.batches j)

end Papers.Paper01.Table
