module

public import Papers.Shared.Combinatorics.BalanceGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

variable {I X : Type*} [Fintype I] [Fintype X] {K M n k g : ℕ}

/-- Deterministic tie perturbations with distinct integer slopes. -/
def score (b : I → ℕ) (x : X) (i : I) :=
  b i + (Fintype.card I+1) * (Fintype.equivFin X x).val * (Fintype.equivFin I i).val

def spread (X I : Type*) [Fintype X] [Fintype I] :=
  (Fintype.card I+1)*Fintype.card X*Fintype.card I

theorem Cut.prefer {b : I → ℕ} {T : Finset I}
    (h : Cut b (spread X I) T) (x : X) {i j : I} (hi : i ∈ T) (hj : j ∉ T) :
    score b x j < score b x i := by
  have he := Nat.mul_le_mul
    (Nat.mul_le_mul_left (Fintype.card I+1) (Fintype.equivFin X x).isLt.le)
    (Fintype.equivFin I j).isLt.le
  exact (Nat.add_le_add_left he _).trans_lt ((h.sep i hi j hj).trans_le (Nat.le_add_right _ _))

def crossSet (X : Type*) [Fintype X] (b w : I → ℕ) (p : I × I) :=
  Finset.univ.filter fun x : X => p.1 ≠ p.2 ∧
    score b x p.2 ≤ score b x p.1 ∧ score w x p.1 ≤ score w x p.2

theorem slopes_separate {a b c e u v : ℕ} (h : a < b) (hl : c ≠ e)
    (h₁ : v + (k+1)*a*e ≤ u + (k+1)*a*c)
    (h₂ : u + (k+1)*a*c ≤ v + (k+1)*a*e + k)
    (h₃ : v + (k+1)*b*e ≤ u + (k+1)*b*c)
    (h₄ : u + (k+1)*b*c ≤ v + (k+1)*b*e + k) : False := by
  rcases lt_or_gt_of_ne hl with hc|hc
  · have hh : (k+1)*a*e + (k+1)*b*c + (k+1) ≤ (k+1)*a*c + (k+1)*b*e := by
      have hm := Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left (b-(a+1)) hc.le)
      have hn := Nat.mul_le_mul_left (k+1) (show _ + 1 ≤ _ from hc)
      rw [show b = a+1+(b-(a+1)) by omega]
      generalize b-(a+1) = m at *
      linarith only [hm,hn]
    omega
  have hh : (k+1)*a*c + (k+1)*b*e + (k+1) ≤ (k+1)*a*e + (k+1)*b*c := by
    have hm := Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left (b-(a+1)) hc.le)
    have hn := Nat.mul_le_mul_left (k+1) (show _ + 1 ≤ _ from hc)
    rw [show b = a+1+(b-(a+1)) by omega]
    generalize b-(a+1) = m at *
    linarith only [hm,hn]
  omega

theorem crossSet_card (X : Type*) [Fintype X] {b w : I → ℕ}
    (hw : ∀ j, b j ≤ w j ∧ w j ≤ b j + Fintype.card I) (p : I × I) :
    (crossSet X b w p).card ≤ 1 := by
  have h (x) (hx : x ∈ crossSet X b w p) :
      score b x p.2 ≤ score b x p.1 ∧ score b x p.1 ≤ score b x p.2 + Fintype.card I := by
    obtain ⟨_,_,h₁,h₂⟩ := Finset.mem_filter.mp hx
    refine ⟨h₁,?_⟩
    unfold score at *
    have := hw p.1
    have := hw p.2
    omega
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hp : (Fintype.equivFin I p.1).val ≠ (Fintype.equivFin I p.2).val :=
    fun e => (Finset.mem_filter.mp hx).2.1 ((Fintype.equivFin I).injective (Fin.ext e))
  apply (Fintype.equivFin X).injective
  apply Fin.ext
  rcases lt_trichotomy (Fintype.equivFin X x).val (Fintype.equivFin X y).val with hl|hl|hl
  · exact False.elim (slopes_separate hl hp (h _ hx).1 (h _ hx).2 (h _ hy).1 (h _ hy).2)
  · exact hl
  exact False.elim (slopes_separate hl hp (h _ hy).1 (h _ hy).2 (h _ hx).1 (h _ hx).2)

/-- At most one pivot per ordered pair can change its maximizing choice. -/
theorem score_changes (X : Type*) [Fintype X] {b w : I → ℕ}
    (hw : ∀ j, b j ≤ w j ∧ w j ≤ b j + Fintype.card I) :
    ∃ S : Finset X, S.card ≤ (Fintype.card I)^2 ∧
      ∀ x ∉ S, ∀ i j, score b x j ≤ score b x i → score w x i ≤ score w x j → i = j := by
  refine ⟨Finset.univ.biUnion (crossSet X b w),?_,fun x hx i j h h' => ?_⟩
  · apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum fun p _ => crossSet_card X hw p).trans
      (by simp [Fintype.card_prod,sq])
  by_contra e
  exact hx (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h,h'⟩⟩)

end Papers.Shared.Balance
