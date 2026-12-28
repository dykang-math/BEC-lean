module

public import Papers.Paper01.Rounds.Proposal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

omit [LinearOrder I] in
theorem product_floor (S : Finset I) (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i)
    (hu : ∀ i ∈ S, r i ≤ 1) :
    1 - ∑ i ∈ S, r i ≤ ∏ i ∈ S, (1 - r i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi h =>
    have hlo : ∀ i ∈ S, 0 ≤ r i := fun _ ha => hr _ (Finset.mem_insert_of_mem ha)
    have hhi : ∀ i ∈ S, r i ≤ 1 := fun _ ha => hu _ (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h hlo hhi)
      (sub_nonneg.mpr (hu i (Finset.mem_insert_self _ _))))
    linarith only [mul_nonneg (hr i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hlo)]

omit [LinearOrder I] in
theorem Load.rate_lt (h : Load D w) (i : I) : 2*θ*w i < 1 := by
  unfold θ
  linarith only [h.single i]

theorem Load.denominator (h : Load D w) (i : I) {r : I → ℝ}
    (hr : ∀ k, 0 ≤ r k) (hu : ∀ k ∈ earlier D i, r k ≤ 2*θ*w k) :
    (1:ℝ)/2 ≤ preceding D r i := by
  apply le_trans _ (product_floor _ r (fun k _ => hr k)
    (fun k hk => (hu k hk).trans (h.rate_lt k).le))
  have hw := (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (earlier_sub D i)
    (fun k _ _ => h.nonneg k)).trans (h.total i)
  have hh := Finset.sum_le_sum hu
  rw [← Finset.mul_sum,θ] at hh
  linarith only [hh,hw]

omit [LinearOrder I] in
theorem proposal_bound {a b : ℝ} (hw : 0 ≤ a) (hd : 1/2 ≤ b) :
    θ * a / b ≤ 2*θ*a := by
  rw [div_le_iff₀ (by linarith : 0 < b)]
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg theta_pos.le hw)]

variable [Fintype I]

theorem Round.rate (h : Round D w p) (i : I) : p.prob i ≤ 2*θ*w i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [h.formula i]
    exact proposal_bound (h.nonneg i) (h.toLoad.denominator i p.nonneg
      (fun k hk => ih k (Finset.mem_filter.mp hk).2))

theorem Round.rate_lt (h : Round D w p) (i : I) : p.prob i < 1 :=
  (h.rate i).trans_lt (h.toLoad.rate_lt i)

theorem Round.le_weight (h : Round D w p) (i : I) : p.prob i ≤ w i :=
  (h.rate i).trans (mul_le_of_le_one_left (h.nonneg i) (by norm_num [θ]))

theorem Round.preceding_pos (h : Round D w p) (i : I) : 0 < preceding D p.prob i :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (h.toLoad.denominator i p.nonneg (fun k _ => h.rate k))

theorem Round.target (h : Round D w p) (i : I) :
    p.prob i * preceding D p.prob i = θ * w i := by
  rw [h.formula i,div_mul_cancel₀ _ (h.preceding_pos i).ne']

theorem Round.rate_lower (h : Round D w p) (i : I) : θ * w i ≤ p.prob i := by
  rw [← h.target i]
  exact mul_le_of_le_one_right (p.nonneg i) (Finset.prod_le_one₀
    (fun k _ => sub_nonneg.mpr (p.atMost k))
    (fun k _ => sub_le_self _ (p.nonneg k)))

end Papers.Paper01.Rounds
