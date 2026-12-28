module

import all Papers.Paper01.FinalResults

/-! Minimal entry point for the closed main results.
    These ascriptions expand the two packing statements and all five
    parts of the threshold result using only standard mathematical objects.
    They introduce no new declarations. -/

open Papers.Paper01 Papers.Shared Filter
open scoped Topology

#check (theorem11 : ∃ n₀ : ℕ, 0 < n₀ ∧
  ∀ n : ℕ, n₀ ≤ n → ∀ (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 →
      ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y))

#check (theorem12 : ∃ D : ℕ, 0 < D ∧
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      D ≤ min H.maxDegree F.maxDegree →
      let d := min H.maxDegree F.maxDegree
      let b := max H.maxDegree F.maxDegree
      let δ := (d : ℝ) ^ (-(1 : ℝ) / 100000)
      let low (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] :=
        Finset.univ.filter fun x =>
          ((2 * Nat.card (G.induce (G.neighborSet x)).edgeSet : ℕ) : ℝ) ≤
            (1 - δ) * (G.maxDegree : ℝ)^2
      ((d : ℝ) * b ≤ (1 - δ) * n ∨
        (d * b ≤ n ∧ δ * n ≤ ((low V H).card : ℝ) ∧
          δ * n ≤ ((low W F).card : ℝ)) ∨
        (d * b ≤ n ∧ ((low V H).card = n ∨ (low W F).card = n))) →
      ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y))

#check (corollary13 :
  let good (ε : ℝ) (k : ℕ) : Prop :=
    ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
        k ≤ min H.maxDegree F.maxDegree →
        ((min H.maxDegree F.maxDegree : ℕ) : ℝ) * max H.maxDegree F.maxDegree ≤ (1 - ε) * n →
        ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y)
  let threshold (ε : ℝ) := sInf {k : ℕ | good ε k}
  let r (ε : ℝ) := ⌊1 / (1 - Real.sqrt ((1 - 2 * ε) / (1 - ε)))⌋₊ + 1
  let mainFrom (n₀ : ℕ) : Prop :=
    ∀ n : ℕ, n₀ ≤ n → ∀ (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
        (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 →
        ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y)
  (∀ ε : ℝ, 0 < ε → ε < 1 → IsLeast {k : ℕ | good ε k} (threshold ε)) ∧
  (∀ ε : ℝ, 1 / 2 < ε → ε < 1 → threshold ε = 0) ∧
  (∀ n₀ : ℕ, 0 < n₀ → mainFrom n₀ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    r ε ≤ threshold ε ∧ threshold ε ≤ max (r ε) ⌈Real.sqrt n₀⌉₊) ∧
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), threshold ε = r ε) ∧
  Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (threshold ε : ℝ) - 2 / ε) (fun _ => (1 : ℝ)))

#check (kimLiu13 : ∀ K : ℕ, ∃ n₀ : ℕ,
  ∀ n : ℕ, n₀ ≤ n → ∀ (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      min H.maxDegree F.maxDegree ≤ K →
      (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 →
      ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y))

#check (largeDegreeBEC : ∃ D : ℕ,
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      D ≤ min H.maxDegree F.maxDegree →
      (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 →
      ∃ e : V ≃ W, ∀ x y, H.Adj x y → ¬ F.Adj (e x) (e y))

#check (all_main_results : Theorem11 ∧ Theorem12 ∧ Corollary13)

#print IsPacking
#print Packs
#print inducedEdges
#print t
#print lowVertices
#print Good
#print d₀
#print KimLiuAt
#print Theorem11
#print Theorem12
#print Corollary13
#print theorem11
#print all_main_results
#print axioms kimLiu13
#print axioms largeDegreeBEC
#print axioms theorem11
#print axioms theorem12
#print axioms corollary13
#print axioms all_main_results
