module

public import Papers.Paper01.Arrays.ChooseRound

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

def past (M : Finset (P × X)) (i : P × X) := flag (i ∈ M)

structure PartialChoice (A : Problem L) (M : Finset (P × X)) : Prop where
  good : ∀ i ∈ M, i ∈ entries L ∧ i ∉ A.forbidden
  unique : ∀ i ∈ M, ∀ k ∈ M, k ∈ A.net.near i → k = i

theorem PartialChoice.feasible (h : PartialChoice A M) : A.feasible M := by
  intro i hi
  obtain ⟨he,hf⟩ := h.good i hi
  refine (mem_available A M i).mpr ⟨he,hf,?_⟩
  intro k hk ha
  have hn : k ∈ A.net.near i := by
    rw [near_entry A he]
    exact Finset.mem_union_right _ ha
  exact (A.separate ha).1 (congrArg Prod.fst (h.unique i hi k hk hn).symm)

theorem PartialChoice.matching (h : PartialChoice A M) : matching L M := by
  intro l
  rw [Finset.card_le_one]
  intro i hi k hk
  obtain ⟨hi,he⟩ := Finset.mem_inter.mp hi
  obtain ⟨hk,hk'⟩ := Finset.mem_inter.mp hk
  exact h.unique k hk i hi (line_near A hk' he)

omit [Fintype P] in
theorem past_union (hd : Disjoint M N) (i : P × X) :
    past (M ∪ N) i = past M i + past N i := by
  by_cases hi : i ∈ M
  · simp [past,flag,hi,Finset.disjoint_left.mp hd hi]
  simp [past,flag,hi]

variable [Fintype X]

theorem past_step (hd : Disjoint M (selected A.net x)) :
    past (M ∪ selected A.net x) = addChosen A.net (past M) x := by
  funext i
  rw [past_union hd,addChosen]
  simp only [past,chosen,mem_selected]

theorem PartialChoice.extend (h : PartialChoice A M)
    (hw : Maintained A T q w) (hr : Round A.net w p) (hx : 0 < p.mass x)
    (hz : ∀ i, 0 < w i → ∀ k ∈ M, k ∉ A.net.near i) :
    PartialChoice A (M ∪ selected A.net x) ∧ Disjoint M (selected A.net x) := by
  have hn := fun i hi => hz i (hr.positive hx hi)
  refine ⟨⟨fun i hi => (Finset.mem_union.mp hi).elim (h.good i)
    (fun hv => hw.allowed i (hr.positive hx hv)),?_⟩,?_⟩
  · intro i hi k hk ha
    rcases Finset.mem_union.mp hi with hm|hm <;> rcases Finset.mem_union.mp hk with hu|hu
    · exact h.unique i hm k hu ha
    · exact (hn k hu i hm (A.net.symm ha)).elim
    · exact (hn i hm k hu ha).elim
    by_contra hne
    exact wins_exclusive (mem_selected.mp hm) (mem_selected.mp hu) (Ne.symm hne) ha
  exact Finset.disjoint_left.mpr fun i hi hm => hn i hm i hi (A.net.self i)

theorem positive_before (hr : Round A.net w p) (hi : 0 < renew A.net w p x i) :
    0 < w i := by
  by_contra! he
  exact hi.not_ge ((hr.renew_le x i).trans
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_pos rho_pos _).le) he))

end Papers.Paper01.Arrays
