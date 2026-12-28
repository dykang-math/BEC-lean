module

public import Papers.Shared.Analysis.CoinExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Greedy

open scoped Classical

/-- A single term of the exponential series suffices for a uniform
    polynomial number of tests. -/
theorem polynomial_cost (k : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C*(n:ℝ)^k ≤ Real.exp (a*n) := by
  obtain ⟨n₀,h⟩ := exists_nat_gt (C*(Nat.factorial (k+1):ℝ)/a^(k+1))
  refine ⟨n₀,fun n hn => ?_⟩
  have h₁ := (div_lt_iff₀ (by positivity : 0 < a^(k+1))).mp
    (h.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast hn))
  have h₂ : 0 ≤ a*(n:ℝ) := by positivity
  have hh := Real.sum_le_exp_of_nonneg h₂ (k+2)
  apply le_trans _ ((Finset.single_le_sum
    (f := fun j : ℕ => (a*n)^j/(Nat.factorial j:ℝ)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (show k+1 < k+2 by omega))).trans hh)
  rw [le_div_iff₀ (by positivity),mul_pow,pow_succ (n:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right h₁.le (show 0 ≤ (n:ℝ)^k by positivity)]

theorem polynomial_requests (k K : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ, m ≤ K*n →
      ((m+m*(m+1)^k:ℕ):ℝ) ≤ Real.exp (a*n) := by
  obtain ⟨N,hN⟩ := polynomial_cost (k+1) ha (↑(2*(K+1)^(k+1) : ℕ))
  refine ⟨N+1,fun n hn m hm => le_trans ?_ (hN n (by omega))⟩
  have hp : 1 ≤ (m+1)^k := Nat.one_le_pow _ _ (by omega)
  have hb : m+1 ≤ (K+1)*n := by rw [add_mul,one_mul]; omega
  have hh : m + m*(m+1)^k ≤ 2*((K+1)*n)^(k+1) := by
    have hl := Nat.mul_le_mul_left m hp
    rw [mul_one] at hl
    rw [pow_succ',two_mul]
    have hq := Nat.mul_le_mul (show m ≤ (K+1)*n by omega) (Nat.pow_le_pow_left hb k)
    omega
  rw [mul_pow,← mul_assoc] at hh
  exact_mod_cast hh

end Papers.Shared.Greedy
