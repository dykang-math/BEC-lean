module

public import Papers.Paper01.Definitions
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace Papers.Paper01

open Papers.Shared Filter
open scoped Topology

def MainAt (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 → Packs H F

/-- Theorem 1.1, for sufficiently large orders. -/
def Theorem11 : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ MainAt n₀

def StabilityAt (dStar : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      dStar ≤ d H F →
      let δ := delta (d H F)
      ((d H F : ℝ) * b H F ≤ (1 - δ) * n ∨
        (d H F * b H F ≤ n ∧
          δ * n ≤ ((lowVertices H δ).card : ℝ) ∧ δ * n ≤ ((lowVertices F δ).card : ℝ)) ∨
        (d H F * b H F ≤ n ∧
          ((lowVertices H δ).card = n ∨ (lowVertices F δ).card = n))) →
      Packs H F

/-- Theorem 1.2, with one threshold for all three alternatives. -/
def Theorem12 : Prop :=
  ∃ dStar : ℕ, 0 < dStar ∧ StabilityAt dStar

def ThresholdBounds (n₀ : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    thresholdR ε ≤ d₀ ε ∧ d₀ ε ≤ max (thresholdR ε) ⌈Real.sqrt n₀⌉₊

/-- Corollary 1.3. Every positive witness for Theorem 1.1 gives the stated upper bound. -/
def Corollary13 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 → IsPackingThreshold ε (d₀ ε)) ∧
  (∀ ε : ℝ, 1 / 2 < ε → ε < 1 → d₀ ε = 0) ∧
  (∀ n₀ : ℕ, 0 < n₀ → MainAt n₀ → ThresholdBounds n₀) ∧
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), d₀ ε = thresholdR ε) ∧
  Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (d₀ ε : ℝ) - 2 / ε) (fun _ => (1 : ℝ))

end Papers.Paper01
