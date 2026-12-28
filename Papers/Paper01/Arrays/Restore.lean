module

public import Papers.Paper01.Arrays.Uncovered
public import Papers.Paper01.Arrays.CutConclusion
public import Papers.Paper01.Arrays.CenterConclusion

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


theorem Run.free (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hζ : RetainScale ζ ζ' q) (j : J) :
    FreeBounds A M ζ ζ' q (θ^2/16) (θ^2/32) 50 j := by
  refine ⟨?_,?_,h.middle_count g hζ j,?_,?_⟩
  · intro x hx
    have hj : rowIndex L x = j := (mem_rows _ _ _).mp hx
    subst j
    refine h.line_count (l := .inl x) g hζ.row (g.a3.1 x) ?_
    simpa [line,lineIndex,row,Finset.sum_product] using g.a5.row_gap hx
  · intro p hp
    have hj := (mem_slots L p j).mp hp
    subst j
    refine h.line_count (l := .inr p) g hζ.col (g.a3.2 p) ?_
    simpa [line,lineIndex,col,Finset.sum_product] using g.a5.col_gap hp
  · intro U hu V hv
    exact h.rectangle_count g hu (hv.trans (Finset.filter_subset ..))
      (fun p hp x hx => ((goodCol_iff A ζ j p).mp (hv hp)).2 x (hu hx))
  intro U hu V hv
  exact h.rectangle_count g (hu.trans (Finset.filter_subset ..)) hv
    (fun p hp x hx => ((goodRow_iff A ζ' j x).mp (hu hx)).2 p (hv hp))

theorem Run.retained (h : Run A T s ζ ζ' q τ 0 M w)
    (g : Setting A T d o s ζ ζ' q τ) (hζ : RetainScale ζ ζ' q) :
    Retained A T s ζ ζ' q (θ^2/16) (θ^2/32) 50 M := by
  have hm := (h.balance g le_rfl).choice
  refine ⟨hm.feasible,hm.matching,?_,?_,?_,h.free g hζ⟩
  · intro S hs
    apply le_trans _ g.duration.tests
    exact_mod_cast h.few hs
  · intro S hs
    exact h.uncovered g hs (byRows L) (fun _ _ _ _ _ hv => Or.inl (Or.inr hv))
      hζ.row.1 g.a3.1
  intro S hs
  exact h.uncovered g hs (byCols L) (fun _ _ _ _ _ hv => Or.inr hv)
    hζ.col.1 g.a3.2

end Papers.Paper01.Arrays
