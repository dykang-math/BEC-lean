module

public import Papers.Paper01.Arrays.Iteration
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}
  {p : Bias (P × X)} {u : P × X → ℝ} {r : ℕ}

attribute [local instance] entryOrder

variable {n τ : ℕ} {x : P × X → Bool} {M N : Finset (P × X)}

variable [Fintype X]


/-- First-round improvement and all later conditional estimates share a single run. -/
theorem Run.lower (h : Run A T s ζ ζ' q n r M w)
    (g : Setting A T d o s ζ ζ' q τ) (hn : n ≤ τ) (hp : 0 < n)
    (F : (P × X → ℝ) → ℝ) (a : ℕ → ℝ)
    (first : ∀ {p : Bias (P × X)}, Round A.net (initial A q) p → ∀ r,
      a (r+1) ≤ p.avg (fun x => F (after A.net 0 (initial A q) p r x)))
    (later : ∀ {w p}, Round A.net w p → ∀ u r,
      F (forecast u w (r+1)) ≤ p.avg (fun x => F (after A.net u w p r x)))
    (control : ∀ u w p r, ∃ z, deviation p q (fun x => F (after A.net u w p r x)) ⊆
      failure A T u w p q ζ ζ' r z) :
    a (n+r) - n*q^2 ≤ F (forecast (past M) w r) := by
  induction h with
  | start => exact (Nat.not_lt_zero _ hp).elim
  | @step n r M w p x h t ih =>
    have hl := Nat.le_of_succ_le hn
    obtain ⟨z,hz⟩ := control (past M) w p r
    have he := (outside_deviation (x := x) (fun hu => t.avoids z (hz hu))).1
    rw [h.after_eq g hl t,show n+1+r = n+(r+1) by omega,Nat.cast_succ]
    apply le_trans _ he
    by_cases hp' : n = 0
    · subst n
      cases h
      rw [past_empty,Nat.zero_add,Nat.cast_zero,zero_add,one_mul]
      exact sub_le_sub (first t.round r) le_rfl
    have hb := (ih hl (Nat.pos_of_ne_zero hp')).trans (later t.round (past M) r)
    linarith only [hb]

variable {Y : Type*} [Fintype Y]

theorem Run.project (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hs : S ∈ T) (B : Slices L Y)
    (hb : ∀ u w p r, projectedBad B A u w p q r S ⊆ testBad A u w p q r S) :
    projected Finset.univ B.fiber (B.coeff S) (forecast 0 (initial A q) τ) - τ*q^2 ≤
      projected Finset.univ B.fiber (B.coeff S) (past M) := by
  let F := projected Finset.univ B.fiber (B.coeff S)
  have he := h.lower g le_rfl g.duration.pos F (fun k => F (forecast 0 (initial A q) k))
    (fun hr r => (hr.projected_avg _ _ _ _ _).ge)
    (fun hr u r => (hr.projected_avg _ _ _ _ _).ge)
    (fun u w p r => ⟨.inr (.inl ⟨S,hs⟩),hb u w p r⟩)
  rw [forecast_zero] at he
  exact he

end Papers.Paper01.Arrays
