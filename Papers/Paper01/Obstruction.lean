module

public import Papers.Paper01.DegreeBounds

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

/-- Equation (1) at a specified vertex. H supplies the average, regardless of degree order. -/
def ObstructionAtVertex {V W : Type*} [Fintype V] [Fintype W] (n : ℕ)
    (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj]
    (v : W) : Prop :=
  let δ := delta (d H F)
  let p := (d H F : ℝ) * b H F
  (1 - δ ^ 2) * (n : ℝ) ^ 2 < averageT H * t F v ∧
    averageT H * t F v ≤ p ^ 2 ∧ p ^ 2 ≤ (n : ℝ) ^ 2

def ObstructionWitness {V W : Type*} [Fintype V] [Fintype W] (n : ℕ)
    (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj] : Prop :=
  ∃ v : W, ObstructionAtVertex n H F v

/-- The same degree threshold works for every order and both orientations. -/
def ObstructionAt (dStar : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      dStar ≤ d H F → d H F * b H F ≤ n → ¬ Packs H F →
        ObstructionWitness n H F ∨ ObstructionWitness n F H

/-- Lemma 3.1. -/
def Lemma31 : Prop := ∃ dStar : ℕ, 0 < dStar ∧ ObstructionAt dStar

variable {V W : Type*} [Fintype V] [Fintype W] {n : ℕ}
  {H : SimpleGraph V} {F : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel F.Adj]

/-- The two weak inequalities are automatic when the degree product is at most n. -/
theorem obstructionAtVertex_of_lt {v : W} (hp : d H F * b H F ≤ n)
    (hlt : (1 - delta (d H F) ^ 2) * (n : ℝ) ^ 2 < averageT H * t F v) :
    ObstructionAtVertex n H F v := by
  refine ⟨hlt, ?_, ?_⟩
  · rw [← maxDegree_sq_mul_eq]
    exact mul_le_mul (averageT_le_maxDegree_sq H) (by exact_mod_cast t_le_maxDegree_sq F v)
      (Nat.cast_nonneg _) (sq_nonneg _)
  · exact_mod_cast Nat.pow_le_pow_left hp 2

end Papers.Paper01
