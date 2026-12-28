module

public import Papers.Paper01.Rounds.Renewal
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats
open Papers.Shared Shared.Coins

variable {I : Type*} {D : Network I} {w f : I → ℝ} {c B : ℝ}

def boost (D : Network I) (w : I → ℝ) (c : ℝ) (f : I → ℝ) (i : I) :=
  f i + c * ∑ j ∈ D.near i, w j * f j

theorem Load.boost_nonneg (h : Load D w) (hc : 0 ≤ c) (hf : ∀ i, 0 ≤ f i) (i : I) :
    0 ≤ boost D w c f i :=
  add_nonneg (hf i) (mul_nonneg hc
    (Finset.sum_nonneg fun j _ => mul_nonneg (h.nonneg j) (hf j)))

theorem Load.boost_le (h : Load D w) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hf : ∀ i, f i ≤ B) (i : I) : boost D w c f i ≤ (1 + c*3) * B := by
  rw [add_mul,one_mul,mul_assoc]
  apply add_le_add (hf i) (mul_le_mul_of_nonneg_left _ hc)
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.total i) hB)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (h.nonneg j)

variable [Fintype I]

theorem Network.sum_flip (D : Network I) (u : I → I → ℝ) :
    (∑ i, ∑ j ∈ D.near i, u i j) = ∑ j, ∑ i ∈ D.near j, u i j := by
  have he (s : Finset I) (f : I → ℝ) :
      (∑ i ∈ s, f i) = ∑ i, if i ∈ s then f i else 0 := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  simp only [he (D.near _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact if_congr ⟨D.symm,D.symm⟩ rfl rfl

theorem Network.boost_dot (D : Network I) (w f t : I → ℝ) (c : ℝ) :
    (∑ i, f i * (t i + c * w i * ∑ j ∈ D.near i, t j)) =
      ∑ i, boost D w c f i * t i := by
  simp only [boost,add_mul,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [D.sum_flip]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Load.boost_total (h : Load D w) (hc : 0 ≤ c) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, w i * boost D w c f i) ≤ (1 + c * 3) * ∑ i, w i * f i := by
  simp only [mul_comm (w _) (boost ..),← D.boost_dot]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ f i * (w i + c*w i*3) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (h.total i) (mul_nonneg hc (h.nonneg i)))) (hf i)
    _ = _ := by ring

end Papers.Paper01.Rounds
