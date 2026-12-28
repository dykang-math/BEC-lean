module

public import Papers.Paper01.Definitions

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

/-- The bounded smaller maximum degree case at a specified order threshold. -/
def KimLiuAt (K n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      d H F ≤ K → (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 → Packs H F

/-- Kim and Liu, arXiv:2612.10346v1, Theorem 1.3. The threshold may depend on K. -/
def KimLiu13 : Prop := ∀ K : ℕ, ∃ n₀ : ℕ, KimLiuAt K n₀

end Papers.Paper01
