module

public import Papers.Shared.Probability.CoinSupport
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*}

def θ : ℝ := 1/100
def ρ : ℝ := 1-θ

theorem theta_pos : 0 < θ := by norm_num [θ]
theorem rho_pos : 0 < ρ := by norm_num [ρ,θ]

/-- Closed neighborhoods of the conflict relation. -/
structure Network (I : Type*) where
  near : I → Finset I
  self : ∀ i, i ∈ near i
  symm : ∀ {i j}, j ∈ near i → i ∈ near j

structure Load (D : Network I) (w : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : ∀ i, ∑ k ∈ D.near i, w k ≤ 3

theorem Load.single {D : Network I} {w : I → ℝ} (h : Load D w) (i : I) : w i ≤ 3 :=
  (Finset.single_le_sum (f := w) (fun k _ => h.nonneg k) (D.self i)).trans (h.total i)

variable [LinearOrder I]

def earlier (D : Network I) (i : I) := (D.near i).filter fun k => k < i

def preceding (D : Network I) (p : I → ℝ) (i : I) :=
  ∏ k ∈ earlier D i, (1 - p k)

/-- Only earlier proposals enter the veto, including unsuccessful proposals. -/
def wins (D : Network I) (x : I → Bool) (i : I) :=
  x i = true ∧ ∀ k ∈ earlier D i, x k = false

def chosen (D : Network I) (x : I → Bool) (i : I) := flag (wins D x i)

def quiet (D : Network I) (S : Finset I) (x : I → Bool) :=
  ∀ i ∈ S, ¬ wins D x i

/-- This contains the recursive formula, not any concentration hypothesis. -/
structure Round (D : Network I) (w : I → ℝ) (p : Bias I) : Prop extends Load D w where
  formula : ∀ i, p.prob i = θ * w i / preceding D p.prob i

variable {D : Network I} {i k : I} {x : I → Bool}

theorem earlier_sub (D : Network I) (i : I) : earlier D i ⊆ D.near i :=
  Finset.filter_subset _ _

theorem not_earlier (D : Network I) (i : I) : i ∉ earlier D i :=
  fun h => (lt_irrefl i) (Finset.mem_filter.mp h).2

theorem wins_exclusive (hx : wins D x i) (hy : wins D x k)
    (hd : i ≠ k) (hne : k ∈ D.near i) : False := by
  rcases lt_or_gt_of_ne hd with hl|hl
  · exact Bool.noConfusion (hx.1.symm.trans (hy.2 i (Finset.mem_filter.mpr ⟨D.symm hne,hl⟩)))
  exact Bool.noConfusion (hy.1.symm.trans (hx.2 k (Finset.mem_filter.mpr ⟨hne,hl⟩)))

theorem wins_restricts (D : Network I) (x : I → Bool) (i : I) :
    wins D x i ↔ restricts (insert i (earlier D i)) (fun k => decide (k = i)) x := by
  constructor
  · rintro ⟨hi,h⟩ k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simpa using hi
    have hn := (Finset.mem_filter.mp hk).2.ne
    simp [h k hk,hn]
  intro hx
  exact ⟨by simpa using hx i (Finset.mem_insert_self _ _),fun k hk => by
    simpa [(Finset.mem_filter.mp hk).2.ne] using hx k (Finset.mem_insert_of_mem hk)⟩

end Papers.Paper01.Rounds
