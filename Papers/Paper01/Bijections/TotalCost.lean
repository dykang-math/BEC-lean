module

public import Papers.Paper01.Bijections.MixedValue
public import Papers.Paper01.Bijections.FixedCosts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}

variable {φ : ↥A.fixed ≃ ↥B.fixed}

/-- Total independent-draw cost at a specified slot-value pair.
The second argument of the first sum concerns conflicts with the old packing. -/
def totalCost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop) (i : I) (p : J ⊕ W) (x : V) :=
  (reqCost G F ε A B i p x + oldCost G F ε A B (blocked G F φ) i p x) +
    (rowCost G F ε A B C i p x + mixCost G F ε A B i p x)

def allowance (ε : ℝ) := 2122 * Real.sqrt ε

theorem Lines.total_small (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) (ho : SmallCost G ε A B C (oldCost G F ε A B (blocked G F φ))
      (26*Real.sqrt ε)) :
    SmallCost G ε A B C (totalCost G F ε A B φ C) (allowance ε) := by
  have hh := ((h.req_small h' he).add ho).add ((h.row_small h' he).add (h.mix_small h' he))
  rw [show 24 * Real.sqrt ε + 26 * Real.sqrt ε + (1792 * Real.sqrt ε + 280 * Real.sqrt ε) =
    allowance ε by unfold allowance; ring] at hh
  exact hh

theorem Ready.total_small (h : Ready G F ε T A B φ C) (he : Room ε T) :
    SmallCost G ε A B C (totalCost G F ε A B φ C) (allowance ε) ∧
    SmallCost F ε B A (Function.swap C) (totalCost F G ε B A φ.symm (Function.swap C))
      (allowance ε) :=
  ⟨h.rows.total_small h.cols he (h.old_left he),h.cols.total_small h.rows he (h.old_right he)⟩

open Filter Topology

theorem eventually_allowance :
    ∀ᶠ k : ℕ in atTop, 8 * 16 * allowance (structuralEpsilon k) ≤ 1 / 4 := by
  have ht : Tendsto (fun k => Real.sqrt (structuralEpsilon k)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp epsilon_tendsto
  rw [Real.sqrt_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/1086464)] with k hk
  unfold allowance
  change Real.sqrt (structuralEpsilon k) ≤ _ at hk
  linarith only [hk]

end Papers.Paper01.Table
