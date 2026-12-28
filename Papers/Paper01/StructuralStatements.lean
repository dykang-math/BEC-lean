module

public import Papers.Paper01.Parameters

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

/-- Proposition 3.2 at a uniform threshold for the smaller degree plus one. -/
def BothAt (s₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      s₀ ≤ s H F → D H * A F ≤ n + 1 →
      (n : ℝ) ≤ (1 + 2 * delta (d H F)) * ↑(D H * A F) →
      averageDeficit H < 3 * psi (s H F) ^ 8 →
      averageDeficit F < 3 * psi (s H F) ^ 8 → Packs H F

def Proposition32 : Prop := ∃ s₀ : ℕ, 0 < s₀ ∧ BothAt s₀

/-- Proposition 3.3 at a uniform threshold. Only F has the lower deficit bound. -/
def ManyAt (s₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      s₀ ≤ s H F → D H * A F ≤ n + 1 →
      (n : ℝ) ≤ (1 + 2 * delta (d H F)) * ↑(D H * A F) →
      averageDeficit H ≤ delta (d H F) →
      3 * psi (s H F) ^ 8 ≤ averageDeficit F → Packs H F

def Proposition33 : Prop := ∃ s₀ : ℕ, 0 < s₀ ∧ ManyAt s₀

end Papers.Paper01
