module

public import Papers.Paper01.Arrays.Advance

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


/-- The two indices count completed and pending rounds. -/
inductive Run (A : Problem L) (T : Finset (Finset (P × X))) (s ζ ζ' q : ℝ) :
    ℕ → ℕ → Finset (P × X) → (P × X → ℝ) → Prop where
  | start (r : ℕ) : Run A T s ζ ζ' q 0 r ∅ (initial A q)
  | step {n r : ℕ} {M : Finset (P × X)} {w : P × X → ℝ}
      {p : Bias (P × X)} {x : P × X → Bool} (h : Run A T s ζ ζ' q n (r+1) M w)
      (t : Step A T s ζ ζ' q (past M) w r p x) :
      Run A T s ζ ζ' q (n+1) r (M ∪ selected A.net x) (renew A.net w p x)

theorem Run.balance (h : Run A T s ζ ζ' q n r M w)
    (g : Setting A T d o s ζ ζ' q τ) (hn : n ≤ τ) : Balance A T q n M w := by
  induction h with
  | start => exact Balance.start A T g.scale.positive.le g.scale.half
  | step h t ih =>
    have hb := ih (Nat.le_of_succ_le hn)
    exact hb.advance g (Nat.le_of_succ_le hn) t

theorem Run.after_eq (h : Run A T s ζ ζ' q n (r+1) M w)
    (g : Setting A T d o s ζ ζ' q τ) (hn : n ≤ τ)
    (t : Step A T s ζ ζ' q (past M) w r p x) :
    forecast (past (M ∪ selected A.net x)) (renew A.net w p x) r =
      after A.net (past M) w p r x := by
  have hb := h.balance g hn
  rw [past_step (hb.choice.extend (g.live hb hn) t.round t.support hb.outside).2]
  rfl

theorem Run.few (h : Run A T s ζ ζ' q n r M w) (hs : S ∈ T) :
    (M ∩ S).card ≤ n * hitLimit s := by
  induction h with
  | start => simp
  | step h t ih =>
    rw [Finset.union_inter_distrib_right, Nat.succ_mul]
    exact (Finset.card_union_le ..).trans
      (Nat.add_le_add ih ((t.few S hs).trans (Nat.sub_le ..)))

theorem Setting.run [Fintype J] (g : Setting A T d o s ζ ζ' q τ)
    (n r : ℕ) (hn : n ≤ τ) : ∃ M w, Run A T s ζ ζ' q n r M w := by
  induction n generalizing r with
  | zero => exact ⟨_,_,.start r⟩
  | succ n ih =>
    have hl := Nat.le_of_succ_le hn
    obtain ⟨M,w,h⟩ := ih (r+1) hl
    obtain ⟨p,x,t⟩ := (g.live (h.balance g hl) hl).choose_round
      g.toHypotheses g.scale g.populated (past M) r
    exact ⟨_,_,h.step t⟩

omit [Fintype X] [Fintype P] in
theorem past_empty : past (∅ : Finset (P × X)) = 0 := by
  funext i
  simp [past,flag]

omit [Fintype X] [Fintype P] in
theorem forecast_zero (u w : P × X → ℝ) : forecast u w 0 = u := by
  funext i
  simp [forecast]

end Papers.Paper01.Arrays
