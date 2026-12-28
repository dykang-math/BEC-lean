module

public import Papers.Shared.GraphTheory.CandidateCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

theorem potential_nonneg (B : Finset W) (F : Finset V) (C : V → Finset W) :
    0 ≤ potential B F C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => excess_nonneg _ _ _

theorem deficit_lower (hc : 0 < c) (hu : 0 < u)
    (hs : 8*τ ≤ ρ*u) (hb : (B.card:ℝ) ≤ 2*c)
    (ha : ρ*c/2 ≤ (A.card:ℝ)) (hl : u*c ≤ (S.card:ℝ))
    (hf : ((S ∩ A).card:ℝ) ≤ τ*c) :
    2*τ*(c:ℝ)^2 ≤ (A.card:ℝ)*S.card - B.card*((S ∩ A).card:ℝ) := by
  linarith only [mul_le_mul ha hl (by positivity) (Nat.cast_nonneg _),
    mul_le_mul hb hf (Nat.cast_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (c:ℝ))]

/-- A large set of unembedded rows cannot all be sparse on a large
    unused set if the total positive covariance is small. -/
theorem available_row (hc : 0 < c) (hρ : 0 < ρ) (hu : 0 < u) (hτ : 0 < τ)
    (hs : 8*τ ≤ ρ*u) (hb : (B.card:ℝ) ≤ 2*c)
    (ha : A ⊆ B) (ha' : ρ*c/2 ≤ (A.card:ℝ)) (hx : X ⊆ F)
    (hn : ρ*c ≤ (X.card:ℝ)) (hl : ∀ x ∈ X, C x ⊆ B ∧ u*c ≤ ((C x).card:ℝ))
    (he : potential B F C < (ρ*τ)^2*(c:ℝ)^4) :
    ∃ x ∈ X, τ*c ≤ ((C x ∩ A).card:ℝ) := by
  by_contra! h
  have hd := candidate_discrepancy (C := C) (fun x hx => (hl x hx).1) hx ha
  have hh := Finset.sum_le_sum (s := X) fun x hx => deficit_lower hc hu hs hb ha'
    (hl x hx).2 (h x hx).le
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have hlow := (mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*τ*(c:ℝ)^2 by positivity)).trans hh
  have h₁ := (pow_le_pow_left₀ (show 0 ≤ ρ*c*(2*τ*(c:ℝ)^2) by positivity) hlow 2).trans hd
  have h₂ : (A.card:ℝ) ≤ 2*c := (Nat.cast_le.mpr (Finset.card_le_card ha)).trans hb
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul h₂ hb (Nat.cast_nonneg _) (by positivity))
    (potential_nonneg B F C)
  have h₄ := mul_lt_mul_of_pos_left he (show 0 < (2:ℝ)*c*(2*c) by positivity)
  linarith only [h₁,h₃,h₄]

end Papers.Shared.Regular
