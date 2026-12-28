module

public import Papers.Paper01.Bijections.TableInput

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.GraphCounts

open Parts Table

/-- Lemma 6.2 at fixed parameters. Frames may retain uncolored candidate
pairs: only the units in b or d count as chosen. -/
def CompletionAt (ε T : ℝ) (k : ℕ) : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : SimpleGraph W) [DecidableRel F.Adj], k ≤ D G → k ≤ D F →
    ∀ (γ γ' a a' : ℝ) (f : Frame G ε) (g : Frame F ε),
    0 < γ → γ ≤ ε^100 → 0 < γ' → γ' ≤ ε^100 → Candidates f γ a → Candidates g γ' a' →
    ∀ (b : ↥g.Z → Finset f.Node) (d : ↥f.Z → Finset g.Node)
      (X : Finset V) (Y : Finset W) (φ : ↥X ≃ ↥Y) (O : ↥f.Z → ↥g.Z → Prop),
    Input ε T f g b d φ O → Extends G F φ

def Lemma62 : Prop :=
  ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k, k₀ ≤ k →
    CompletionAt (structuralEpsilon k) ((Real.log (k:ℝ))^2) k

end Papers.Paper01
