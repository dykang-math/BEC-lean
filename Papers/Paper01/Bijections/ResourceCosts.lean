module

public import Papers.Paper01.Bijections.OldCellSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- A bound usable at either resource of a row prescription.
The value sum includes even the positions not listing the value. -/
structure SmallCost (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (f : I → J ⊕ W → V → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ i p x, 0 ≤ f i p x
  position : ∀ i p, p ∈ Slots B C i → ∑ x ∈ choices G ε A i p, f i p x ≤ b
  value : ∀ i x, x ∈ A.values i → ∑ p ∈ Slots B C i, f i p x ≤ b

omit [Fintype I] [Fintype W] in
theorem SmallCost.add {f g : I → J ⊕ W → V → ℝ} {a b : ℝ}
    (hf : SmallCost G ε A B C f a) (hg : SmallCost G ε A B C g b) :
    SmallCost G ε A B C (fun i p x => f i p x + g i p x) (a+b) := by
  refine ⟨fun i p x => add_nonneg (hf.nonneg i p x) (hg.nonneg i p x),?_,?_⟩
  · intro i p hp
    rw [Finset.sum_add_distrib]
    exact add_le_add (hf.position i p hp) (hg.position i p hp)
  intro i x hx
  rw [Finset.sum_add_distrib]
  exact add_le_add (hf.value i x hx) (hg.value i x hx)

def reqCost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (x : V) :=
  fee G ε A i p * flag (violation G F ε A B i p x)

theorem Lines.req_small (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C))
    (he : Room ε T) :
    SmallCost G ε A B C (reqCost G F ε A B) (24*Real.sqrt ε) := by
  refine ⟨fun _ _ _ => mul_nonneg (fee_nonneg ..) (flag_nonneg _),?_,?_⟩
  · intro i p hp
    apply (h.req_position h'.divided he hp).trans
    linarith only [he.shrink (by decide : 2 ≤ 2),he.pos,he.le_sqrt]
  intro i x hx
  exact (h.req_value h' he hx).trans (mul_le_mul_of_nonneg_left he.le_sqrt (by norm_num))

theorem Rectangles.small (hd : Rectangles G F ε A B R)
    (h : Lines G F ε T A B C) (h' : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hs : ∀ i x, x ∈ A.values i →
      (∑ j ∈ line C i, oldCost G F ε A B R i (.inl j) x) ≤ 24*Real.sqrt ε) :
    SmallCost G ε A B C (oldCost G F ε A B R) (26*Real.sqrt ε) := by
  refine ⟨fun _ _ _ => mul_nonneg (fee_nonneg ..)
    (mul_nonneg (price_nonneg ..) (hits_nonneg ..)),fun i p hp => ?_,fun i x hx => ?_⟩
  · exact (hd.position h h' he hp).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (Real.sqrt_nonneg _))
  rw [Slots,Finset.sum_disjSum]
  exact (add_le_add (hs i x hx) (hd.batch h he hx)).trans_eq (by ring)

theorem empty_cost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (C : I → J → Prop) (he : ∀ x y, ¬R x y) :
    SmallCost G ε A B C (oldCost G F ε A B R) (26*Real.sqrt ε) := by
  have hh (i : I) (p : J ⊕ W) (x : V) : oldCost G F ε A B R i p x = 0 := by
    simp [oldCost,hits,flag,he]
  constructor <;> intros <;> simp only [hh,Finset.sum_const_zero] <;> positivity

end Papers.Paper01.Table
