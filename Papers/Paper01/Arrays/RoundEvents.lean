module

public import Papers.Paper01.Arrays.CutProbability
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

variable {j : J} {b : ℝ}

open Shared MeasureTheory

variable [Fintype X] {Φ : (P × X → Bool) → ℝ}
  {F H : Set (P × X → Bool)} {a : ℝ}

abbrev Anchor (P X J : Type*) (T : Finset (Finset (P × X))) :=
  (X ⊕ P) ⊕ (↥T ⊕ J)

def core (L : Layout P X J) (T : Finset (Finset (P × X))) :
    Anchor P X J T → Finset (P × X) :=
  Sum.elim (line L) (Sum.elim Subtype.val (square L))

def lineBad (A : Problem L) (u w : P × X → ℝ) (p : Bias (P × X)) (q : ℝ) (r : ℕ)
    (l : X ⊕ P) :=
  deviation p q (proxy A.net w p (line L l) (rest A l)) ∪
  deviation p q (fun x => reserveStat A (line L l) (lineIndex L l) 1
    (after A.net u w p r x))

def projectedBad {Y : Type*} [Fintype Y] (B : Slices L Y) (A : Problem L)
    (u w : P × X → ℝ) (p : Bias (P × X)) (q : ℝ) (r : ℕ) (S : Finset (P × X)) :=
  deviation p q (fun x => projected Finset.univ B.fiber (B.coeff S)
    (after A.net u w p r x))

def testBad (A : Problem L) (u w : P × X → ℝ) (p : Bias (P × X)) (q : ℝ) (r : ℕ)
    (S : Finset (P × X)) :=
  deviation p q (proxy A.net w p S (axes L)) ∪
  projectedBad (byRows L) A u w p q r S ∪ projectedBad (byCols L) A u w p q r S

def cutBad (A : Problem L) (u w : P × X → ℝ) (p : Bias (P × X)) (q : ℝ) (r : ℕ)
    (j : J) (C : Finset P × Finset X) :=
  deviation p q (fun x => reserveStat A (C.1 ×ˢ C.2) j (size L j)
    (after A.net u w p r x))

def squareBad (A : Problem L) (u w : P × X → ℝ) (p : Bias (P × X))
    (q ζ ζ' : ℝ) (r : ℕ) (j : J) :=
  deviation p q (countStat A.net (center A ζ ζ' j) (1 / size L j)) ∪
    ⋃ C ∈ cuts L j, cutBad A u w p q r j C

/-- Each square carries one event for all of its rectangles. -/
def failure (A : Problem L) (T : Finset (Finset (P × X))) (u w : P × X → ℝ)
    (p : Bias (P × X)) (q ζ ζ' : ℝ) (r : ℕ) : Anchor P X J T → Set (P × X → Bool) :=
  Sum.elim (lineBad A u w p q r)
    (Sum.elim (fun t => testBad A u w p q r t.val) (squareBad A u w p q ζ ζ' r))

theorem Maintained.cuts_rare (h : Maintained A T q w) (h₄ : A4 A q)
    (hr : Round A.net w p) (hq : 0 < q) (ht : q ≤ tailLimit 100)
    (u : P × X → ℝ) (r : ℕ) (j : J) :
    Rare A p (square L j) (price q) (⋃ C ∈ cuts L j, cutBad A u w p q r j C) := by
  have hu : q ≤ 1/16 := ht.trans ((min_le_left ..).trans (by norm_num))
  have he (C : Finset P × Finset X) (hc : C ∈ cuts L j) :=
    h.rectangle h₄ hq (hu.trans (by norm_num)) p u r (cut_sub hc)
  constructor
  · apply Finset.measurableSet_biUnion
    exact fun C hc => (he C hc).scope.deviation_on p q
  apply (measureReal_biUnion_finset_le (cuts L j) (cutBad A u w p q r j)).trans
  apply (Finset.sum_le_sum (s := cuts L j) (fun C hc =>
    (he C hc).control.tail hr hq ht (size_pos L j))).trans
  rw [Finset.sum_const,nsmul_eq_mul,cuts_card,Nat.cast_pow,Nat.cast_ofNat]
  exact rectangle_price (Nat.cast_pos.mp (size_pos L j)) hq hu

theorem Maintained.failure_rare (h : Maintained A T q w)
    (h₁ : A1 L T d o s q) (h₂ : A2 L T q) (h₄ : A4 A q)
    (hr : Round A.net w p) (hq : 0 < q) (ht : q ≤ tailLimit 100)
    (u : P × X → ℝ) (ζ ζ' : ℝ) (r : ℕ) (z : Anchor P X J T) :
    Rare A p (core L T z) (3 * price q) (failure A T u w p q ζ ζ' r z) := by
  have hu : q ≤ 1/2 := ht.trans ((min_le_left ..).trans (by norm_num))
  have hv := hu.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hp := price_pos q
  rcases z with l|t|j
  · exact (((h.line_estimate h₁ h₄ hq hu hr l).rare hr hq ht).union
      ((h.line_margin h₄ hq hv p u r l).rare hr hq ht)).mono (by linarith only [hp])
  · have hs := h₂ _ t.property
    have he := (h.test_estimate h₁ h₄ hq hu hr h₂ t.property).rare hr hq ht
    have hb := ((byRows L).estimate h hq hv hs p u r).rare hr hq ht
    have hc := ((byCols L).estimate h hq hv hs p u r).rare hr hq ht
    exact ((he.union hb).union hc).mono (by linarith)
  exact (((h.middle_estimate h₁ hq hv p ζ ζ' j).rare hr hq ht).union
    (h.cuts_rare h₄ hr hq ht u r j)).mono (by linarith only [hp])

end Papers.Paper01.Arrays
