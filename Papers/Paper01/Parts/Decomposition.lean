module

public import Papers.Paper01.Parts.Nonedges
public import Papers.Paper01.Parts.CoveredParts
public import Papers.Paper01.Parts.PartDeficit

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

/-- All bounds C2-C4 for a part with the specified center. -/
structure PartSpec (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (z : V) : Prop where
  mem : z ∈ cluster G ε z
  least : ∀ v ∈ cluster G ε z, vertexDeficit G z ≤ vertexDeficit G v
  size : |((cluster G ε z).card : ℝ) - width G| ≤ 4*tolerance G ε z
  cut : boundary G (cluster G ε z) / width G ≤ 4*tolerance G ε z
  total : ∑ v ∈ cluster G ε z, vertexDeficit G v ≤ 4*tolerance G ε z
  internal : ∀ v ∈ cluster G ε z, (1-3*ε)*width G ≤ into G v (cluster G ε z)
  external : ∀ v ∉ cluster G ε z, into G v (cluster G ε z) ≤ (1-ε/3)*width G
  nonedges : ∃ M, Pairs Gᶜ (cluster G ε z) M ∧ M.card = quota G (cluster G ε z) ∧
    (cluster G ε z).card - D G ≤ M.card

/-- The greedy centers, C1 and the bounds on each individual part. -/
structure Decomposition (G : SimpleGraph V) [DecidableRel G.Adj] (ε γ : ℝ) (Z : Finset V) :
    Prop where
  centers : Centers G ε γ Z
  disjoint : ∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → Disjoint (cluster G ε z) (cluster G ε y)
  high : ∀ v ∈ outside G ε Z, γ ≤ vertexDeficit G v
  remaining : ((outside G ε Z).card : ℝ) ≤ averageDeficit G * Fintype.card V / γ
  parts : ∀ z ∈ Z, PartSpec G ε z

theorem Centers.decomposition (g : Centers G ε γ Z) (h : Scale ε γ) :
    Decomposition G ε γ Z := by
  refine ⟨g,g.disjoint h (Finset.Subset.refl _),fun _ hv => g.high hv,
    g.outside_bound h.gamma,?_⟩
  intro z hz
  have hl := g.low hz
  exact ⟨h.center hl,fun _ hv => g.least h hz hv,h.card_bound G z,h.boundary_bound G z,
    h.sum_bound G z,fun _ hv => h.internal hl hv,fun _ hv => h.external hl hv,h.nonedges hl⟩

theorem Scale.decompose (h : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ Z, Decomposition G ε γ Z := by
  obtain ⟨Z,g⟩ := h.greedy (Finset.Subset.refl (eligible G γ))
  exact ⟨Z,Centers.decomposition g h⟩

end Papers.Paper01.Parts
