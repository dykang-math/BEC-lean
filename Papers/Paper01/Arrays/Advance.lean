module

public import Papers.Paper01.Arrays.Balance
import Mathlib.Tactic.Ring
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

/-- The tests include every nonempty incompatible set. -/
structure Setting (A : Problem L) (T : Finset (Finset (P × X))) (d o : ℕ)
    (s ζ ζ' q : ℝ) (τ : ℕ) : Prop extends Hypotheses A T d o s ζ ζ' q where
  scale : RoundScale d o s q
  duration : Schedule s q τ
  populated : ∀ U ∈ T, U.Nonempty
  includes : ∀ e ∈ entries L, (A.I e).Nonempty → A.I e ∈ T

omit [Fintype X] in
theorem Setting.live (g : Setting A T d o s ζ ζ' q τ) (h : Balance A T q n M w)
    (hn : n ≤ τ) : Maintained A T q w :=
  h.maintained g.duration hn g.a2 g.a4 g.includes g.scale.positive g.scale.half

theorem Balance.advance (h : Balance A T q n M w)
    (g : Setting A T d o s ζ ζ' q τ) (hn : n ≤ τ)
    (t : Step A T s ζ ζ' q (past M) w r p x) :
    Balance A T q (n+1) (M ∪ selected A.net x) (renew A.net w p x) := by
  have hw := g.live h hn
  have hq := g.scale.positive
  have hr := t.round
  refine ⟨(h.choice.extend hw hr t.support h.outside).1,hr.renew_nonneg x,
    fun i hi => h.good i (positive_before hr hi),?_,?_,?_,?_⟩
  · intro i hi k hk he
    rcases Finset.mem_union.mp hk with hk|hk
    · exact h.outside i (positive_before hr hi) k hk he
    exact hi.ne' (renew_zero hk (A.net.symm he) w p)
  · intro i
    apply (hr.renew_le x i).trans
    apply (mul_le_mul_of_nonneg_left (h.growth i) (inv_nonneg.mpr (pow_pos rho_pos 3).le)).trans_eq
    rw [pow_succ ρ n,mul_pow,mul_inv]
    ring
  · intro l
    have he : x ∉ lineBad A (past M) w p q r l := t.avoids (.inl l)
    have ha := (hw.trim_line g.a1 g.a4 hq g.scale.half l).next_weight hr hq.le
      (show x ∉ deviation p q (proxy A.net w p (line L l) (rest A l)) from
        fun h' => he (Or.inl h'))
    rw [Nat.cast_succ]
    linarith only [ha,h.lines l]
  intro S hs
  have he : x ∉ testBad A (past M) w p q r S := t.avoids (.inr (.inl ⟨S,hs⟩))
  have ha := (hw.trim_test g.a1 g.a4 hq g.scale.half (g.a2 S hs)).next_weight hr hq.le
    (show x ∉ deviation p q (proxy A.net w p S (axes L)) from
      fun h' => he (Or.inl (Or.inl h')))
  rw [Nat.cast_succ]
  linarith only [ha,h.tests S hs]

end Papers.Paper01.Arrays
