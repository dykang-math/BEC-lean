module

public import Papers.Paper01.Bijections.PositionFamily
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

def fee (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J) (i : I)
    (p : J ⊕ W) : ℝ := 1 / (choices G ε A i p).card

def requiresAt (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) (B : Side W J I)
    (p : J ⊕ W) (j : J) : Prop :=
  match p with
  | .inl l => l = j
  | .inr y => ε*width F < into F y (B.part j)

def violation (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i : I) (p : J ⊕ W)
    (x : V) :=
  ¬Marked G ε A i p ∧ ∃ j, requiresAt F ε B p j ∧ sees G (A.batch j) x

omit [Fintype I] [Fintype W] in
theorem fee_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (A : Side V I J) (i : I) (p : J ⊕ W) : 0 ≤ fee G ε A i p :=
  one_div_nonneg.mpr (Nat.cast_nonneg _)

omit [Fintype I] in
theorem Lines.fee_le (h : Lines G F ε T A B C) (he : Room ε T) (hp : p ∈ Slots B C i) :
    fee G ε A i p ≤ 4/(ε*width G) := by
  have h0 := mul_pos he.pos (width_pos G)
  rw [fee]
  apply (one_div_le_one_div_of_le (by positivity) (h.list_size he hp)).trans_eq
  rw [one_div,inv_div]

omit [Fintype I] in
theorem Lines.full_fee (h : Lines G F ε T A B C) (he : Room ε T)
    (hn : ¬Marked G ε A i p) : fee G ε A i p ≤ 2/width G := by
  rw [fee,unrestricted hn]
  have h0 := width_pos G
  apply (one_div_le_one_div_of_le (by positivity) (h.many he i)).trans_eq
  rw [one_div,inv_div]

omit [Fintype I] in
theorem Lines.light_requirement (h : Lines G F ε T A B C) (he : Room ε T)
    (hp : p ∈ Slots B C i) (hn : ¬Marked G ε A i p) (hr : requiresAt F ε B p j) :
    ((blockedValues G A i j).card:ℝ) ≤ ε^3*width G := by
  have hm : ¬ (markedSet G ε A i j).Nonempty := by
    cases p with
    | inl l =>
      change l = j at hr
      subst l
      exact hn
    | inr y =>
      intro ht
      have ht' : ε*width F < into F y (B.part j) := hr
      exact h.separate i j ht ⟨y,Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mp hp,
        (mul_le_mul_of_nonneg_right (pow_le_of_le_one he.pos.le he.one (by decide : 15 ≠ 0))
          (width_pos F).le).trans_lt ht'⟩⟩
  have hb := blockedValues_le G A i j
  rw [batch_arcs G ε,Finset.not_nonempty_iff_eq_empty.mp hm] at hb
  rw [show arcs G ∅ (A.part i) = 0 by simp [arcs],zero_add] at hb
  exact hb.trans (h.light i j)

omit [Fintype I] in
theorem Divided.requirements (h' : Divided B)
    (he : Room ε T) (p : J ⊕ W) :
    ((Finset.univ.filter (requiresAt F ε B p)).card:ℝ) ≤ ε⁻¹ := by
  cases p with
  | inl l =>
    rw [show Finset.univ.filter (requiresAt F ε B (.inl l)) = {l} by
      ext j; simp [requiresAt,eq_comm]]
    simpa using (one_le_inv₀ he.pos).mpr he.one
  | inr y =>
    let S := Finset.univ.filter (requiresAt F ε B (.inr y))
    have hh := Finset.sum_le_sum (s := S) fun j hj =>
      (show ε * width F < into F y (B.part j) from (Finset.mem_filter.mp hj).2).le
    rw [Finset.sum_const,nsmul_eq_mul,disjoint_into F y S B.part h'.distinct] at hh
    apply le_of_mul_le_mul_right _ (mul_pos he.pos (width_pos F))
    exact (hh.trans ((into_le_degree F y _).trans (degree_lt_width F y).le)).trans_eq
      (inv_mul_cancel_left₀ he.pos.ne' _).symm

end Papers.Paper01.Table
