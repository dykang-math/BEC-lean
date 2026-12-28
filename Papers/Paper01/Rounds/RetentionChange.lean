module

public import Papers.Paper01.Rounds.Influence
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
     {Φ : (I → Bool) → ℝ} {f : I → ℝ}

def difference (D : Network I) (x y : I → Bool) (i : I) :=
  |chosen D x i - chosen D y i|

theorem abs_flag_le (a b : Prop) : |flag a - flag b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [flag_nonneg a,flag_nonneg b,flag_le_one a,flag_le_one b]

theorem quiet_change (D : Network I) (S : Finset I) (x y : I → Bool) :
    |flag (quiet D S x) - flag (quiet D S y)| ≤ ∑ i ∈ S, difference D x y i := by
  by_cases h : ∀ i ∈ S, wins D x i ↔ wins D y i
  · have he : quiet D S x ↔ quiet D S y :=
      forall_congr' fun i => forall_congr' fun hi => not_congr (h i hi)
    rw [he,sub_self,abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  apply (abs_flag_le _ _).trans
  apply le_trans _ (Finset.single_le_sum (f := difference D x y)
    (fun _ _ => abs_nonneg _) hi)
  by_cases hx : wins D x i <;> by_cases hy : wins D y i <;>
    simp [hx,hy,difference,chosen,flag] at hne ⊢

variable [Fintype I]

theorem Round.renew_change (h : Round D w p) (x y : I → Bool) (i : I) :
    |renew D w p x i - renew D w p y i| ≤
      2 * w i * ∑ j ∈ D.near i, difference D x y j := by
  unfold renew
  rw [← mul_sub,abs_mul,abs_of_nonneg (h.factor_nonneg i)]
  exact mul_le_mul (h.factor_two i) (quiet_change ..) (abs_nonneg _)
    (mul_nonneg (by norm_num) (h.nonneg i))

/-- Only possible outcomes are compared. -/
def Changes (D : Network I) (w : I → ℝ) (p : Bias I) (Φ : (I → Bool) → ℝ) (f : I → ℝ) :=
  ∀ x y, 0 < p.mass x → 0 < p.mass y →
    |Φ x - Φ y| ≤ ∑ i, f i *
      (|chosen D x i - chosen D y i| + |renew D w p x i - renew D w p y i|)

theorem Changes.retentions (hc : Changes D w p Φ f) (h : Round D w p)
    (hf : ∀ i, 0 ≤ f i) (hx : 0 < p.mass x) (hy : 0 < p.mass y) :
    |Φ x - Φ y| ≤ ∑ i, boost D w 2 f i * difference D x y i := by
  rw [← D.boost_dot]
  exact (hc x y hx hy).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.renew_change x y i)) (hf i))

end Papers.Paper01.Rounds
