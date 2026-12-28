module

public import Papers.Paper01.BlockConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {q N M k a b H D : ℝ}

theorem Scale.cap_power (h : Scale q N) {i e : ℕ} (he : 200 * i ≤ e) :
    (blockCap q : ℝ) ^ i * q ^ e ≤ 4 ^ i := by
  have hq := h.1
  calc
    _ ≤ (4 * (q ^ 200)⁻¹) ^ i * q ^ (200 * i) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h.cap _)
        (pow_le_pow_of_le_one hq.le h.le_one he) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_mul, ← mul_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq.ne'), mul_one]

theorem Scale.cap_half (h : Scale q N) : (blockCap q : ℝ) ≤ N / 2 := by
  have hq := h.1
  have hh : q ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ hq.le h.2.1 4).trans (by norm_num)
  have he : q ^ 2000 ≤ q ^ 200 * (1/16) := by
    apply (pow_le_pow_of_le_one hq.le h.le_one (by decide : (200 + 4 : ℕ) ≤ 2000)).trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hr : 16 * (q ^ 200)⁻¹ ≤ (q ^ 2000)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity), mul_inv, inv_inv, mul_comm, ← one_div]
    exact he
  linarith [h.cap, h.2.2]

theorem Scale.budget_quarter (h : Scale q N)
    (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) : k ≤ N / 4 := by
  have h₁ : (k + 1) / N ≤ 1 / 4 := by linarith [h.ratio_small hk, h.sq_le]
  rw [div_le_iff₀ h.pos] at h₁
  linarith

theorem Scale.budget_eight (h : Scale q N)
    (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) :
    k ≤ 6 * (q ^ 8)⁻¹ ∧ 1 ≤ (q ^ 8)⁻¹ := by
  exact ⟨(h.budget hk).trans (mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (pow_pos h.1 4) (pow_pos h.1 8)).mpr
        (pow_le_pow_of_le_one h.1.le h.le_one (by decide))) (by norm_num)),
    (one_le_inv₀ (pow_pos h.1 8)).mpr (pow_le_one₀ h.1.le h.le_one)⟩

/-- This estimate also works after exposing a whole block. -/
theorem sparse_hits_cost (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ))
    (hm : N / 2 ≤ M) (ha : a ≤ k) (hb : b ≤ 1024 * N) :
    a + b / (M - k) ≤ 8192 * (q ^ 8)⁻¹ := by
  obtain ⟨h₁,h₂⟩ := h.budget_eight hk
  have hd := h.budget_quarter hk
  have hu : b / (M - k) ≤ 4096 := by
    rw [div_le_iff₀ (by linarith [h.pos] : 0 < M - k)]
    linarith
  linarith

theorem sparse_pair_cost (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ))
    (hk₀ : 0 ≤ k) (ha : 0 ≤ a) (ha' : a ≤ k)
    (hm : a * b * D ≤ 1536 * N) (hp : H ≤ 1536 * N ^ 2) :
    a ^ 2 + 2 * a * b * D / (N - k) + H / ((N - k) * (N - k - 1)) ≤
      8192 * (q ^ 8)⁻¹ := by
  obtain ⟨hl,hh⟩ := h.remaining hk hk₀
  have hm₁ : 2 * a * b * D / (N - k) ≤ 3072 * 2 := by
    rw [div_le_iff₀ (by linarith : 0 < N - k)]
    linarith
  have hm₂ : H / ((N - k) * (N - k - 1)) ≤ 1536 * 4 := by
    have hden := denominator_lower h.pos hl
    rw [div_le_iff₀ (by nlinarith [h.pos] : 0 < (N-k)*(N-k-1))]
    linarith
  have hf : a ^ 2 ≤ 36 * (q ^ 8)⁻¹ := by
    apply (pow_le_pow_left₀ ha (ha'.trans (h.budget hk)) 2).trans_eq
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have hm₃ : 2 * a * b * D / (N - k) + H / ((N - k) * (N - k - 1)) ≤ 12288 := by
    linarith
  have hr : 2 ≤ (q ^ 8)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pow_pos h.1 8)]
    exact (pow_le_of_le_one h.1.le h.le_one (by decide : (8:ℕ) ≠ 0)).trans
      (by rw [← one_div]; exact h.2.1)
  linarith

theorem sparse_threshold (hq : 0 < q) (hu : q ≤ 1 / 1024) :
    8192 * (q ^ 8)⁻¹ + q ^ 2 * (1 + 8192 * (q ^ 8)⁻¹) ≤ (q ^ 10)⁻¹ := by
  have hx : q ^ 2 ≤ 1 / 65536 := (pow_le_pow_left₀ hq.le hu 2).trans (by norm_num)
  have hy : 1 ≤ (q ^ 8)⁻¹ :=
    (one_le_inv₀ (pow_pos hq 8)).mpr (pow_le_one₀ hq.le (by linarith))
  calc
    _ ≤ 65536 * (q ^ 8)⁻¹ := by
      have he := mul_le_of_le_one_left
        (show 0 ≤ 1 + 8192 * (q ^ 8)⁻¹ by positivity)
        (show q ^ 2 ≤ 1 by linarith)
      linarith
    _ ≤ _ := by
      rw [show q ^ 10 = q ^ 2 * q ^ 8 from pow_add q 2 8, mul_inv]
      exact mul_le_mul_of_nonneg_right
        ((le_inv_comm₀ (by norm_num) (pow_pos hq 2)).mpr (by rwa [← one_div])) (by positivity)

end Papers.Paper01.Blocks
