module

public import Papers.Paper01.Bijections.FixedCosts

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

/-- Independent draws *with* replacement; empty lists get mass zero. -/
def priceOf (S : Finset V) : ℝ := 1 / S.card

def hit (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U : Finset V) :=
  priceOf U * into G x U

def edgeCost (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :=
  priceOf U * (priceOf S * arcs G U S)

omit [Fintype V] in
theorem priceOf_nonneg (U : Finset V) : 0 ≤ priceOf U :=
  one_div_nonneg.mpr (Nat.cast_nonneg _)

omit [Fintype V] in
theorem normalized (U : Finset V) : priceOf U * U.card ≤ 1 := by
  rcases U.eq_empty_or_nonempty with rfl|hu
  · simp
  rw [priceOf,one_div,inv_mul_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hu)).ne']

theorem hit_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U : Finset V) :
    0 ≤ hit G x U := mul_nonneg (priceOf_nonneg _) (into_nonneg ..)

theorem hit_one (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U : Finset V) :
    hit G x U ≤ 1 :=
  (mul_le_mul_of_nonneg_left (into_le_card ..) (priceOf_nonneg _)).trans (normalized _)

theorem edge_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    0 ≤ edgeCost G U S :=
  mul_nonneg (priceOf_nonneg _) (mul_nonneg (priceOf_nonneg _) (arcs_nonneg ..))

theorem edge_symm (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    edgeCost G U S = edgeCost G S U := by
  rw [edgeCost,edgeCost,arcs_symm,mul_left_comm]

theorem edge_sum (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    edgeCost G U S = ∑ x ∈ U, priceOf U * hit G x S := by
  simp only [hit,edgeCost,arcs,Finset.mul_sum]

theorem edge_one (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    edgeCost G U S ≤ 1 := by
  rw [edge_sum]
  apply (Finset.sum_le_sum (fun x _ =>
    mul_le_of_le_one_right (priceOf_nonneg U) (hit_one G x S))).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact normalized _

theorem edge_given (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    edgeCost G {x} S = hit G x S := by
  simp [edge_sum,priceOf]

theorem hit_given (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    hit G x {y} = flag (G.Adj x y) := by
  simp [hit,priceOf,into_sum]

theorem hit_sum (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    ∑ x ∈ U, hit G x S = priceOf S * arcs G U S := by
  simp only [hit,arcs,Finset.mul_sum]

end Papers.Paper01.Table
