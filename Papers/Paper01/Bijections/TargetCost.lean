module

public import Papers.Paper01.Bijections.CompliantSlots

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

variable {φ : ↥A.fixed ≃ ↥B.fixed} {R : V → W → Prop}

/-- Possible opposite endpoints of an assignment at a row slot. -/
def targets (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (i : I) (p : J ⊕ W) : Finset W :=
  match p with
  | .inl j => choices F ε B j (.inl i : I ⊕ W)
  | .inr y => {y}

def price (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (i : I) (p : J ⊕ W) : ℝ :=
  1 / (targets F ε B i p).card

/-- E2 weight at a given row placement. The opposite endpoint can be fixed. -/
def oldCost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (R : V → W → Prop)
    (i : I) (p : J ⊕ W) (x : V) :=
  fee G ε A i p * (price F ε B i p * hits R x (targets F ε B i p))

omit [Fintype V] [Fintype W] in
theorem hits_nonneg (R : V → W → Prop) (x : V) (Y : Finset W) : 0 ≤ hits R x Y :=
  Finset.sum_nonneg fun _ _ => flag_nonneg _

omit [Fintype V] [Fintype W] in
theorem hits_card (R : V → W → Prop) (x : V) (Y : Finset W) : hits R x Y ≤ Y.card := by
  rw [hits,flag_sum]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

omit [Fintype V] [Fintype W] in
theorem incidence_mono (R : V → W → Prop) {X U : Finset V} {Y Z : Finset W} (hx : X ⊆ U)
    (hy : Y ⊆ Z) : incidence R X Y ≤ incidence R U Z :=
  (Finset.sum_le_sum fun x _ => hits_mono R x hy).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => hits_nonneg ..))

omit [Fintype V] [Fintype W] in
theorem incidence_swap (R : V → W → Prop) (X : Finset V) (Y : Finset W) :
    incidence (Function.swap R) Y X = incidence R X Y := by
  simp only [incidence,hits,Function.swap]
  rw [Finset.sum_comm]

omit [Fintype J] in
theorem price_nonneg (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (i : I) (p : J ⊕ W) : 0 ≤ price F ε B i p := one_div_nonneg.mpr (Nat.cast_nonneg _)

omit [Fintype J] [Fintype V] in
theorem price_bound (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (i : I) (p : J ⊕ W) (R : V → W → Prop) (x : V) :
    price F ε B i p * hits R x (targets F ε B i p) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (hits_card ..) (price_nonneg ..)).trans ?_
  rw [price,one_div]
  by_cases h : ((targets F ε B i p).card:ℝ) = 0
  · rw [h,mul_zero]; exact zero_le_one
  exact (inv_mul_cancel₀ h).le

end Papers.Paper01.Table
