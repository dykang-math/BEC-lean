module

public import Papers.Shared.GraphTheory.Packing
public import Papers.Shared.GraphTheory.Neighborhood
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Papers.Paper01

open Papers.Shared

variable {V W : Type*}

def d [Fintype V] [Fintype W] (H : SimpleGraph V) (F : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel F.Adj] : ℕ :=
  min H.maxDegree F.maxDegree

def b [Fintype V] [Fintype W] (H : SimpleGraph V) (F : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel F.Adj] : ℕ :=
  max H.maxDegree F.maxDegree

def delta (d : ℕ) : ℝ :=
  (d : ℝ) ^ (-(1 : ℝ) / 100000)

def t (G : SimpleGraph V) (v : V) : ℕ :=
  2 * inducedEdges G (G.neighborSet v)

variable [Fintype V] (G : SimpleGraph V)

/-- The manuscript uses the average only for positive order. Division gives zero at order zero. -/
def averageT : ℝ :=
  (∑ v, (t G v : ℝ)) / Fintype.card V

variable [DecidableRel G.Adj]

def lowVertices (η : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => (t G v : ℝ) ≤ (1 - η) * (G.maxDegree : ℝ) ^ 2

def vertexDeficit (v : V) : ℝ :=
  1 - (t G v : ℝ) / ((G.maxDegree : ℝ) + 1) ^ 2

def averageDeficit : ℝ :=
  1 - averageT G / ((G.maxDegree : ℝ) + 1) ^ 2

/-- A single bound for every order, including zero. -/
def Good (ε : ℝ) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      k ≤ d H F → (d H F : ℝ) * b H F ≤ (1 - ε) * n → Packs H F

def IsPackingThreshold (ε : ℝ) (k : ℕ) : Prop :=
  IsLeast {j : ℕ | Good ε j} k

/-- The corollary separately asserts that this infimum is attained. -/
def d₀ (ε : ℝ) : ℕ :=
  sInf {k : ℕ | Good ε k}

def thresholdX (ε : ℝ) : ℝ :=
  1 / (1 - Real.sqrt ((1 - 2 * ε) / (1 - ε)))

def thresholdR (ε : ℝ) : ℕ :=
  ⌊thresholdX ε⌋₊ + 1

end Papers.Paper01
