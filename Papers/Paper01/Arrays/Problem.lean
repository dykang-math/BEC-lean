module

public import Papers.Paper01.Arrays.Lines

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}

/-- The fixed matching L.rows numbers the rows of each square by its columns.
Nothing requires the matching to be allowed or compatible. -/
structure Problem (L : Layout P X J) where
  forbidden : Finset (P × X)
  on_board : forbidden ⊆ entries L
  I : P × X → Finset (P × X)
  valid : ∀ e, I e ⊆ entries L
  symm : ∀ {e i}, i ∈ I e → e ∈ I i
  separate : ∀ {e i}, i ∈ I e → e.1 ≠ i.1 ∧ e.2 ≠ i.2

/-- Ordered incompatible pairs are counted before removing forbidden entries. -/
def Problem.gain (A : Problem L) (e : P × X) :=
  ∑ i ∈ A.I e, entryWeight L i.1 * entryMass L (A.I e ∩ A.I i)

def Problem.colMax (A : Problem L) (p : P) :=
  (rowsAt L (L.slot p)).sup' (rows_nonempty L _) fun x => A.gain (p,x)

def Problem.rowMax (A : Problem L) (x : X) :=
  (slots L (rowIndex L x)).sup' (slots_nonempty L _) fun p => A.gain (p,x)

def occurrences (T : Finset (Finset (P × X))) (e : P × X) := T.filter (e ∈ ·)

def A1 (L : Layout P X J) (T : Finset (Finset (P × X))) (d o : ℕ) (s q : ℝ) : Prop :=
  (∀ j, (q ^ 100)⁻¹ ≤ (size L j : ℝ) ∧ (size L j : ℝ) ≤ s ^ d) ∧
    ∀ e ∈ entries L, ((occurrences T e).card : ℝ) ≤ s ^ o

def SmallTest (L : Layout P X J) (q : ℝ) (U : Finset (P × X)) : Prop :=
  U ⊆ entries L ∧ entryMass L U ≤ 10 ∧
    ∀ l, entryMass L (U ∩ line L l) ≤ q ^ 100

def A2 (L : Layout P X J) (T : Finset (Finset (P × X))) (q : ℝ) : Prop :=
  ∀ U ∈ T, SmallTest L q U

def A3 (A : Problem L) (ζ ζ' : ℝ) : Prop :=
  (∀ x, entryMass L (A.forbidden ∩ row L x) ≤ ζ ^ 5 / 2) ∧
  (∀ p, entryMass L (A.forbidden ∩ col L p) ≤ ζ' ^ 5 / 2)

def A4 (A : Problem L) (q : ℝ) : Prop :=
  ∀ e ∈ entries L, entryMass L (A.I e) ≤ 1 + q / 2 ∧
    ∀ j, entryMass L (A.I e ∩ square L j) ≤ q ^ 100

/-- Take the worst row separately in each column, and conversely. -/
def A5 (A : Problem L) (ζ ζ' : ℝ) : Prop :=
  ∀ j, (∑ p ∈ slots L j, A.colMax p) / size L j ≤ 1 - ζ / 2 ∧
    (∑ x ∈ rowsAt L j, A.rowMax x) / size L j ≤ 1 - ζ' / 2

structure Hypotheses (A : Problem L) (T : Finset (Finset (P × X)))
    (d o : ℕ) (s ζ ζ' q : ℝ) : Prop where
  parameters : GraphParameters s ζ ζ' q
  a1 : A1 L T d o s q
  a2 : A2 L T q
  a3 : A3 A ζ ζ'
  a4 : A4 A q
  a5 : A5 A ζ ζ'

def Problem.available (A : Problem L) (M : Finset (P × X)) :=
  (entries L \ A.forbidden).filter fun i => Disjoint (A.I i) M

/-- All members are allowed entries and no two conflict. -/
def Problem.feasible (A : Problem L) (M : Finset (P × X)) : Prop :=
  M ⊆ A.available M

def Placement (A : Problem L) (T : Finset (Finset (P × X))) (s : ℝ) : Prop :=
  ∃ M, A.feasible M ∧ (∀ l, (M ∩ line L l).card = 1) ∧
    ∀ U ∈ T, ((M ∩ U).card : ℝ) ≤ (Real.log s) ^ 2

theorem mem_available (A : Problem L) (M : Finset (P × X)) (e : P × X) :
    e ∈ A.available M ↔ e ∈ entries L ∧ e ∉ A.forbidden ∧ ∀ i ∈ M, i ∉ A.I e := by
  rw [Problem.available, Finset.mem_filter, Finset.mem_sdiff, disjoint_comm,
    Finset.disjoint_left, and_assoc]

theorem feasible_iff (A : Problem L) (M : Finset (P × X)) :
    A.feasible M ↔ M ⊆ entries L ∧ Disjoint M A.forbidden ∧
      ∀ i ∈ M, ∀ e ∈ M, i ∉ A.I e := by
  constructor
  · intro h
    have ht := fun e he => (mem_available A M e).mp (h he)
    exact ⟨fun e he => (ht e he).1,
      Finset.disjoint_left.mpr fun e he => (ht e he).2.1,
      fun i hi e he => (ht e he).2.2 i hi⟩
  · rintro ⟨h₁,h₂,h₃⟩ e he
    exact (mem_available A M e).mpr
      ⟨h₁ he, Finset.disjoint_left.mp h₂ he, fun i hi => h₃ i hi e he⟩

theorem Problem.gain_nonneg (A : Problem L) (e : P × X) : 0 ≤ A.gain e :=
  Finset.sum_nonneg fun i _ => mul_nonneg (entryWeight_pos L i.1).le (mass_nonneg L _)

/-- Equal finite row and column fibers suffice to number arbitrary labeled squares. -/
theorem layout_of_equal_fibers [Fintype X] (c : P → J) (r : X → J)
    (hc : Function.Surjective c)
    (he : ∀ j, (Finset.univ.filter fun p => c p = j).card =
      (Finset.univ.filter fun x => r x = j).card) :
    ∃ L : Layout P X J, L.slot = c ∧ rowIndex L = r := by
  let f : ∀ j, {p // c p = j} ≃ {x // r x = j} := fun j =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact he j)
  let e := Equiv.ofFiberEquiv f
  refine ⟨⟨c,e,hc⟩,rfl,?_⟩
  funext x
  change c (e.symm x) = r x
  exact (Equiv.ofFiberEquiv_map f (e.symm x)).symm.trans (congrArg r (e.apply_symm_apply x))

theorem placement_empty [IsEmpty J] (A : Problem L) (T : Finset (Finset (P × X))) (s : ℝ) :
    Placement A T s := by
  refine ⟨∅,Finset.empty_subset _,fun l => isEmptyElim (lineIndex L l),?_⟩
  intro U _
  simpa using sq_nonneg (Real.log s)

end Papers.Paper01.Arrays
