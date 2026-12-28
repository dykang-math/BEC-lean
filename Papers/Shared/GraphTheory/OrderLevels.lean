module

public import Papers.Shared.Probability.RandomRank
public import Papers.Shared.GraphTheory.BalancedHom
public import Papers.Shared.GraphTheory.HajnalSzemeredi
public import Papers.Shared.Probability.IndependentDraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

open Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {R : SimpleGraph I}
  {X S : Finset V} {T : Finset I} {L : V → Finset I} {r : V → ℕ}
  {x y : V} {m d h k D : ℕ} {a e : ℝ} {c : V → Fin (d+1)}

def group (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x : V) :=
  insert x (G.neighborFinset x ∩ X)

def level (c : V → Fin (d+1)) (σ : V → Fin (D+1)) (x : V) :=
  (σ x).val*(d+1) + (c x).val

omit [Fintype V] in
theorem level_lt {σ : V → Fin (D+1)} (h : σ y < σ x) :
    level c σ y < level c σ x := by
  have h₁ := Nat.mul_le_mul_right (d+1) (show (σ y).val + 1 ≤ (σ x).val from h)
  have := (c y).isLt
  unfold level
  rw [add_mul,one_mul] at h₁
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem level_schedule (c : V → Fin (d+1)) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (σ : V → Fin (D+1)) :
    (∀ x, level c σ x < (D+1)*(d+1)) ∧
    (∀ x y, G.Adj x y → level c σ x ≠ level c σ y) := by
  constructor
  · intro x
    have := (c x).isLt
    have h := Nat.mul_le_mul_right (d+1) (σ x).isLt
    rw [Nat.succ_mul] at h
    unfold level
    omega
  intro x y e he
  rcases lt_trichotomy (σ x) (σ y) with h|h|h
  · exact (level_lt (c := c) h).ne he
  · apply hc x y e
    unfold level at he
    rw [h] at he
    exact Fin.ext (Nat.add_left_cancel he)
  exact (level_lt (c := c) h).ne he.symm

theorem overlap_size (hd : G.maxDegree ≤ d) (x : V) :
    ((zone G x).biUnion (fun y => zone G y)).card ≤ (d+1)^2 := by
  have h (y) : (zone G y).card ≤ d+1 := by
    rw [card_zone]
    exact Nat.succ_le_succ ((G.degree_le_maxDegree _).trans hd)
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (s := zone G x) (fun y _ => h y)).trans
    (by rw [Finset.sum_const,smul_eq_mul,sq];exact Nat.mul_le_mul_right _ (h x))

theorem overlap_outside (h : y ∉ (zone G x).biUnion fun z => zone G z) :
    Disjoint (zone G x) (zone G y) :=
  Finset.disjoint_left.mpr fun z hx hy => h (Finset.mem_biUnion.mpr ⟨z,hx,zone_comm.mp hy⟩)

theorem group_rank (σ : V → Fin (D+1)) (c : V → Fin (d+1))
    (hne : ¬ ∃ y ∈ G.neighborFinset x, σ x = σ y) :
    (before G X (level c σ) x).card ≤ early (group G X x) σ x := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy,e,ht⟩ := mem_before.mp hy
  have hn := (G.mem_neighborFinset _ _).mpr e
  refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hn,hy⟩),?_⟩
  rcases lt_trichotomy (σ y) (σ x) with h|h|h
  · exact h
  · exact False.elim (hne ⟨y,hn,h.symm⟩)
  exact False.elim (ht.not_ge (level_lt (c := c) h).le)

theorem before_reads (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x : V)
    (c : V → Fin (d+1)) (D m k : ℕ) :
    Reads (zone G x) (fun σ : V → Fin (D+1) => flag ((before G X (level c σ) x).card*m < k)) := by
  intro σ τ he
  have h : before G X (level c σ) x = before G X (level c τ) x := by
    ext y
    rw [mem_before,mem_before]
    by_cases e : G.Adj x y
    · simp only [level,he x (mem_zone.mpr (Or.inl rfl)),he y (mem_zone.mpr (Or.inr e))]
    simp [e]
  exact congrArg (fun S : Finset V => flag (S.card*m < k)) h

end Papers.Shared.Balance
