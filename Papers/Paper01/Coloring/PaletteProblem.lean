module

public import Papers.Shared.GraphTheory.Relabeling
public import Papers.Paper01.Coloring.PaletteWatch
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

def level (s : ℝ) := (Real.log s)^2

/-- Every component of the complement has even order. -/
def EvenParts (G : SimpleGraph V) :=
  ∀ c : Gᶜ.ConnectedComponent, Even (Nat.card ↥c.supp)

/-- Hypotheses D1-D4 of the prescribed palette problem. -/
structure Problem (s γ β : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (n : I → ℕ)
    (T : Finset (Finset V)) (B : V → I → Prop) : Prop where
  colors : Real.sqrt s ≤ Fintype.card I
  total : ∑ i, n i = Fintype.card V
  tests : ∀ Z ∈ T, (Z.card:ℝ) ≤ 2*Fintype.card I
  closed : ∀ x, (G.degree x:ℝ)+1 ≤ (1+β)*Fintype.card I
  triangles : ∀ x, (t G x:ℝ) ≤ (1-γ)*(Fintype.card I:ℝ)^2
  few : FewSmall β n
  parity : 0 < Fintype.card V → (∀ i, 0 < n i → n i = 2) → EvenParts G
  atVertex : ∀ x, ((row B x).card:ℝ) ≤ β*min (Fintype.card I:ℝ) (Fintype.card V:ℝ)
  atColor : ∀ i, ((col B i).card:ℝ) ≤ β*Fintype.card V
  divided : Divided s n Γ T

/-- Indexed classes of the prescribed sizes, including empty classes. -/
structure Split (n : I → ℕ) (C : I → Finset V) : Prop where
  card : ∀ i, (C i).card = n i
  cover : ∀ x, ∃ i, x ∈ C i
  unique : ∀ ⦃x i j⦄, x ∈ C i → x ∈ C j → i = j

structure Partition (s : ℝ) (G : SimpleGraph V) (n : I → ℕ)
    (T : Finset (Finset V)) (C : I → Finset V) : Prop extends Split n C where
  free : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y
  tests : ∀ i, ∀ Z ∈ T, ((C i ∩ Z).card:ℝ) ≤ level s

def Permitted (B : V → I → Prop) (C : I → Finset V) (i a : I) :=
  ∀ x ∈ C i, ¬ B x a

def Fits (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :=
  ∀ x ∈ Y, ((X ∩ G.neighborFinset x).card:ℝ) ≤ level s

def Compatible (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :=
  Fits s G X Y ∧ Fits s G Y X

structure Solution (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : SimpleGraph I)
    (n : I → ℕ) (T : Finset (Finset V)) (B : V → I → Prop)
    (C : I → Finset V) : Prop extends Partition s G n T C where
  permitted : ∀ i, Permitted B C i i
  nearby : ∀ i j, Γ.Adj i j → Fits s G (C i) (C j)

def Solvable (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : SimpleGraph I)
    (n : I → ℕ) (T : Finset (Finset V)) (B : V → I → Prop) :=
  ∃ C, Solution s G Γ n T B C

end Papers.Paper01.Coloring
