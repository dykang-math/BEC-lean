module

public import Papers.Shared.Combinatorics.TwoWayRounding
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Tables

open scoped Classical
open Papers.Shared.Rounding
variable {I J : Type*} [Fintype I] [Fintype J] {D A R M N n : ℕ}
  {f : I → ℕ} {g : J → ℕ} {v : I → ℝ} {u : J → ℝ}

/-- Real open-cell margins, with all subtractions taken in the reals. -/
def margin (D : ℕ) (f : I → ℕ) (v : I → ℝ) (i : I) : ℝ := D - (f i : ℝ) - v i

/-- For a row R+N is n-M. For a column exchange the roles of M and N. -/
structure Profile (D R N : ℕ) (f : I → ℕ) (v : I → ℝ) : Prop where
  balance : Fintype.card I * D = R + N + ∑ i, f i
  total : ∑ i, v i = (N : ℝ)
  nonneg : ∀ i, 0 ≤ v i
  feasible : ∀ i, 0 ≤ margin D f v i
  bound : ∀ i, margin D f v i ≤ (D : ℝ)*R/(R+N:ℝ)

/-- All consequences of reading back the class sizes on one side. -/
structure Realized (D N : ℕ) (f : I → ℕ) (v : I → ℝ) (o t : I → ℕ) : Prop where
  account : ∀ i, o i + t i + f i = D
  cells : ∀ i, Rounds (margin D f v i) (o i)
  classes : ∀ i, Rounds (v i) (t i)
  total : ∑ i, t i = N
  zeros : ∀ i, v i = 0 → t i = 0

theorem Profile.sum (h : Profile D R N f v) : ∑ i, margin D f v i = (R : ℝ) := by
  simp only [margin,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h.total]
  have ha := congrArg (Nat.cast : ℕ → ℝ) h.balance
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_sum] at ha
  linarith only [ha]

theorem Profile.read (h : Profile D R N f v) {o : I → ℕ}
    (hr : ∀ i, Rounds (margin D f v i) (o i)) (ho : ∑ i, o i = R) :
    ∃ t, Realized D N f v o t := by
  let t := fun i => D-f i-o i
  have hf (i) : f i ≤ D := by
    have hh := h.feasible i
    unfold margin at hh
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [hh,h.nonneg i]
  have ht (i) : o i ≤ D-f i ∧ Rounds (v i) (t i) := by
    apply (hr i).complement (h.feasible i) (h.nonneg i)
    rw [margin,Nat.cast_sub (hf i),sub_add_cancel]
  have he (i) : o i + t i + f i = D := by
    have hl := (ht i).1
    have hh := hf i
    unfold t
    omega
  refine ⟨t,he,hr,fun i => (ht i).2,?_,?_⟩
  · have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ho,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,h.balance] at hh
    exact Nat.add_left_cancel (Nat.add_right_cancel hh)
  intro i hi
  have hh := (ht i).2
  rw [hi] at hh
  exact hh.zero

end Papers.Paper01.Tables
