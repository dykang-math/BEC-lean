module

public import Papers.Shared.GraphTheory.RegularDensity
public import Papers.Shared.GraphTheory.LocalRegularity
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

variable [Fintype W] [Fintype I] {i j : I} {b : ℝ}

def reduced (G : SimpleGraph W) [DecidableRel G.Adj] (U : I → Finset W)
    (ε p : ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ G.IsUniform ε (U i) (U j) ∧ p ≤ density G (U i) (U j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.trans_eq (density_comm G _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cost of sparse pairs can be paid entirely with nonneighbors. -/
theorem System.sparse (s : System G U c ε η) (hp : p ≤ 1)
    (hb : ∀ x B, (miss G x B:ℝ) ≤ b) (i : I) (J : Finset I)
    (hs : ∀ j ∈ J, density G (U i) (U j) < p) :
    (J.card:ℝ)*((1-p)*c) ≤ b := by
  have hn : 0 < ((U i).card:ℝ) := by exact_mod_cast s.pos.trans_le (s.size i).1
  apply le_of_mul_le_mul_right _ hn
  have h (j) (hj : j ∈ J) :
      (1-p)*c*((U i).card:ℝ) ≤ ∑ x ∈ U i, (miss G x (U j):ℝ) := by
    rw [miss_sum,mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_sub_left (hs j hj).le _) hn.le)
      (Nat.cast_le.mpr (s.size j).1) (Nat.cast_nonneg _)
      (mul_nonneg (sub_nonneg.mpr ((hs j hj).le.trans hp)) hn.le)
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,Finset.sum_comm] at hh
  apply hh.trans
  simp_rw [miss_parts G s.disjoint]
  exact (Finset.sum_le_sum (s := U i) (fun x _ => hb x _)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,mul_comm])

theorem System.reduced_miss (s : System G U c ε η) (hp : p ≤ 1)
    (hb : ∀ x B, (miss G x B:ℝ) ≤ b) (i : I) (J : Finset I) :
    ((miss (reduced G U ε p) i J:ℝ) - 1 - η*Fintype.card I)*((1-p)*c) ≤ b := by
  let L := J.filter fun j => density G (U i) (U j) < p
  have ht : (J.filter fun j => ¬ (reduced G U ε p).Adj i j) ⊆
      {i} ∪ badRow G U ε i ∪ L := by
    intro j hj
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
    by_cases h : density G (U i) (U j) < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h⟩)
    apply Finset.mem_union_left
    by_cases e : i = j
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr e.symm)
    exact Finset.mem_union_right _ (mem_badRow.mpr
      ⟨e,fun h' => he ⟨e,h',le_of_not_gt h⟩⟩)
  have ha := (Finset.card_le_card ht).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at ha
  have hl : (miss (reduced G U ε p) i J:ℝ) ≤ 1 + ((badRow G U ε i).card:ℝ) + L.card :=
    by exact_mod_cast ha
  have hb' := s.sparse hp hb i L (fun _ h => (Finset.mem_filter.mp h).2)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hl,s.row i])
    (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))) hb'

end Papers.Shared.Regular
