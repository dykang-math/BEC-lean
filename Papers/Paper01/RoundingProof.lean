module

public import Papers.Paper01.Tables.RoundCells
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.Rounding
open Tables

/-- Lemma 7.1. Natural subtraction is used for R only under its strict positivity
hypothesis. The real margins use ordinary subtraction. -/
def Lemma71 : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (n D A M N : ℕ)
    (f : I → ℕ) (g : J → ℕ) (v : I → ℝ) (u : J → ℝ),
    let R := n-M-N
    D*A ≤ n+1 → 0 < R →
    Fintype.card I * D = n-M + ∑ i, f i →
    Fintype.card J * A = n-N + ∑ j, g j →
    (∀ i, 0 ≤ v i) → (∀ j, 0 ≤ u j) →
    ∑ i, v i = (N : ℝ) → ∑ j, u j = (M : ℝ) →
    (∀ i, 0 ≤ margin D f v i ∧ margin D f v i ≤ (D:ℝ)*R/((n:ℝ)-M)) →
    (∀ j, 0 ≤ margin A g u j ∧ margin A g u j ≤ (A:ℝ)*R/((n:ℝ)-N)) →
    RoundedTable D A R M N f g v u

theorem lemma71 : Lemma71 := by
  intro I J _ _ n D A M N f g v u R hd hr hf hg hv hu hn hm hi hj
  have he : n = R+M+N := by unfold R at *; omega
  have hx : (n:ℝ) - M = R+(N:ℝ) := by
    rw [he,Nat.cast_add,Nat.cast_add]; ring
  have hy : (n:ℝ) - N = R+(M:ℝ) := by
    rw [he,Nat.cast_add,Nat.cast_add,add_sub_cancel_right]
  apply round_table hr (by rwa [he] at hd)
  · refine ⟨by omega,hn,hv,fun i => (hi i).1,fun i => ?_⟩
    rw [← hx]; exact (hi i).2
  refine ⟨by omega,hm,hu,fun j => (hj j).1,fun j => ?_⟩
  rw [← hy]; exact (hj j).2

end Papers.Paper01
