module

public import Papers.Shared.GraphTheory.RegularSystems
public import Papers.Shared.GraphTheory.Nonneighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

open Finpartition
variable {W I : Type}
  {G : SimpleGraph W} [DecidableRel G.Adj] {U : I → Finset W}
  {A B S T : Finset W} {n k m c K L : ℕ} {ε η α p : ℝ}

def density (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) : ℝ :=
  (G.edgeDensity A B : ℝ)

theorem density_comm (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    density G A B = density G B A := by
  rw [density,density,G.edgeDensity_comm]

theorem density_unit (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    density G A B ∈ Set.Icc (0:ℝ) 1 := by
  unfold density
  exact ⟨by exact_mod_cast G.edgeDensity_nonneg A B,by exact_mod_cast G.edgeDensity_le_one A B⟩

theorem hits_sum (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    ∑ x ∈ A, (hitsIn G x B:ℝ) = density G A B * A.card * B.card := by
  have hh : ∑ x ∈ A, hitsIn G x B = (G.interedges A B).card := by
    simp only [hitsIn,Finset.card_filter,SimpleGraph.interedges_def,Finset.sum_product]
  rw [← Nat.cast_sum,hh,density,G.edgeDensity_def]
  push_cast
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  rcases B.eq_empty_or_nonempty with rfl|hb
  · simp [SimpleGraph.interedges_def]
  rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero
    (Nat.cast_ne_zero.mpr ha.card_pos.ne') (Nat.cast_ne_zero.mpr hb.card_pos.ne'))]

theorem miss_sum (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    ∑ x ∈ A, (miss G x B:ℝ) = (1-density G A B) * A.card * B.card := by
  have h := Finset.sum_congr (s₁ := A) rfl (fun x _ =>
    show (hitsIn G x B:ℝ) + miss G x B = B.card by exact_mod_cast hits_miss G x B)
  rw [Finset.sum_add_distrib,hits_sum,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem miss_parts (G : SimpleGraph W) [DecidableRel G.Adj]
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (B : Finset I) (x : W) :
    ∑ i ∈ B, (miss G x (U i):ℝ) = miss G x (B.biUnion U) := by
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  simp only [miss,Finset.card_filter]
  exact (Finset.sum_biUnion (show (B : Set I).PairwiseDisjoint U from
    fun i _ j _ h => hd i j h)).symm

end Papers.Shared.Regular
