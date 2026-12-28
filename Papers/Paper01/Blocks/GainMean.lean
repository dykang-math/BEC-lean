module

public import Papers.Paper01.Blocks.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays

variable {q N ζ A B a b : ℝ}

theorem gain_budget (hn : 0 < N) (hq : 0 < q) (hu : q ≤ 1/1024)
    (hz : q ≤ ζ) (hab : a*b ≤ (1-ζ)*N^2)
    (hb : a*B^2 ≤ 4*N^2) :
    a*(b + 4*q^2*B^2)/N^2 + 7*q^2 ≤ 1 - ζ/2 := by
  have he := pow_pos hn 2
  rw [← le_sub_iff_add_le, div_le_iff₀ he]
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hq.le) he.le
  have hi := mul_le_mul_of_nonneg_right hz he.le
  linarith only [hv,hi,hab,mul_le_mul_of_nonneg_left hb (sq_nonneg q),mul_pos hq he]

theorem gain_mean_le {I : Type*} (U : Finset I) (hU : U.Nonempty)
    (f g : I → ℝ) (hn : 0 < N) (hq : 0 < q) (hu : q ≤ 1/1024)
    (hz : q ≤ ζ) (ha : 0 ≤ a) (hx : 0 ≤ A) (hA : a ≤ A^2) (hB : 0 < B) (hp : A*B ≤ 2*N)
    (hab : a*b ≤ (1-ζ)*N^2)
    (hm : avg U (fun i => g i / B^2) ≤ b / B^2 + 4*q^2)
    (hf : ∀ i ∈ U, f i ≤ a*g i / N^2 + 7*q^2) :
    avg U f ≤ 1 - ζ/2 := by
  have hc : (0:ℝ) < U.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  have ht : a*B^2 ≤ 4*N^2 := by
    apply (mul_le_mul_of_nonneg_right hA (sq_nonneg _)).trans
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hx hB.le) hp 2).trans_eq (by ring)
  have hv : avg U g ≤ b + 4*q^2*B^2 := by
    have hx : avg U g / B^2 ≤ b / B^2 + 4*q^2 := by
      apply le_trans _ hm
      simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
      exact le_of_eq (by ring)
    have hi := (div_le_iff₀ (pow_pos hB 2)).mp hx
    rwa [add_mul,div_mul_cancel₀ _ (pow_pos hB 2).ne'] at hi
  apply le_trans _ (gain_budget hn hq hu hz hab ht)
  apply le_trans (b := a * avg U g / N^2 + 7*q^2)
  · unfold avg
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hf) hc.le).trans_eq
    simp only [div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    field_simp
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv ha)
    (sq_nonneg _)) le_rfl

end Papers.Paper01.Blocks
