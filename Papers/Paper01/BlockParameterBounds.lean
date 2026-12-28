module

public import Papers.Shared.Analysis.MomentExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

/-- Uniform numerical range used after choosing the block parameter. -/
def Scale (q N : ℝ) : Prop := 0 < q ∧ q ≤ 1 / 2 ∧ (q ^ 2000)⁻¹ / 2 ≤ N

variable {q N k : ℝ}

theorem block_order (q : ℝ) : momentOrder (q ^ 2) = ⌈(q ^ 4)⁻¹⌉₊ := by
  rw [momentOrder, ← pow_mul]

theorem Scale.pos (h : Scale q N) : 0 < N :=
  lt_of_lt_of_le (by have := h.1; positivity) h.2.2

theorem Scale.le_one (h : Scale q N) : q ≤ 1 := h.2.1.trans (by norm_num)

theorem Scale.sq_le (h : Scale q N) : q ^ 2 ≤ 1 / 2 :=
  (pow_le_of_le_one h.1.le h.le_one (by decide : (2 : ℕ) ≠ 0)).trans h.2.1

theorem Scale.budget (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) :
    k ≤ 6 * (q ^ 4)⁻¹ := by
  have ho : 1 ≤ (q ^ 4)⁻¹ :=
    one_le_inv₀ (pow_pos h.1 4) |>.mpr (pow_le_one₀ h.1.le h.le_one)
  rw [block_order] at hk
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (q ^ 4)⁻¹ by positivity)]

theorem Scale.mass_loss (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) :
    k * q ^ 190 ≤ 6 * q ^ 186 := by
  apply (mul_le_mul_of_nonneg_right (h.budget hk) (by positivity : 0 ≤ q ^ 190)).trans_eq
  rw [show q ^ 190 = q ^ 4 * q ^ 186 from pow_add q 4 186, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ h.1.ne')]

theorem Scale.ratio_loss (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) :
    (k + 1) / N ≤ 14 * q ^ 1996 := by
  have ho := (one_le_inv₀ (pow_pos h.1 4)).mpr (pow_le_one₀ h.1.le h.le_one)
  rw [div_le_iff₀ h.pos]
  calc
    _ ≤ 7 * (q ^ 4)⁻¹ := by linarith [h.budget hk]
    _ = 14 * q ^ 1996 * ((q ^ 2000)⁻¹ / 2) := by
      rw [show q ^ 2000 = q ^ 1996 * q ^ 4 from pow_add q 1996 4, mul_inv]
      have hq := pow_ne_zero 1996 h.1.ne'
      conv_rhs => rw [mul_comm _ ((q ^ 1996)⁻¹ * (q ^ 4)⁻¹ / 2)]
      rw [show (q ^ 1996)⁻¹ * (q ^ 4)⁻¹ / 2 * (14 * q ^ 1996) =
          7 * (q ^ 4)⁻¹ * (q ^ 1996 * (q ^ 1996)⁻¹) by ring,
        mul_inv_cancel₀ hq, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2.2 (by positivity)

theorem Scale.small_power (h : Scale q N) {n : ℕ} (hn : 12 ≤ n) :
    14 * q ^ n ≤ q ^ 2 / 64 := by
  have hp : q ^ 10 ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_left₀ h.1.le h.2.1 _
  calc
    _ ≤ 14 * q ^ (2 + 10 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.1.le h.le_one hn) (by norm_num)
    _ = q ^ 2 * (14 * q ^ 10) := by rw [pow_add]; ring
    _ ≤ q ^ 2 * (1 / 64) := mul_le_mul_of_nonneg_left (by norm_num at hp; linarith) (sq_nonneg q)
    _ = _ := by ring

theorem Scale.mass_small (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) :
    k * q ^ 190 ≤ q ^ 2 / 64 :=
  (h.mass_loss hk).trans ((mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 14)
    (by positivity : 0 ≤ q ^ 186)).trans (h.small_power (by decide)))

theorem Scale.ratio_small (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ)) :
    (k + 1) / N ≤ q ^ 2 / 64 :=
  (h.ratio_loss hk).trans (h.small_power (by decide))

theorem Scale.remaining (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ))
    (hk₀ : 0 ≤ k) : N / 2 ≤ N - k - 1 ∧ 2 ≤ N - k := by
  have hh : (k + 1) / N ≤ 1 / 2 := by linarith [h.ratio_small hk, h.sq_le]
  rw [div_le_iff₀ h.pos] at hh
  constructor <;> linarith

theorem light_fraction {x m : ℝ} (hq : 0 < q) (hx : x ≤ (q ^ 10)⁻¹)
    (hm : (q ^ 200)⁻¹ ≤ m) : x / m ≤ q ^ 190 := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hm)]
  apply hx.trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ q ^ 190))
  rw [show q ^ 200 = q ^ 190 * q ^ 10 from pow_add q 190 10, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_mul]

variable {A B D H T B' : ℝ}

theorem mass_one (h : Scale q N) (ha : A ≤ q ^ 2 / 64) : A ≤ 1 := by
  linarith [h.sq_le]

theorem mixed_cost (ha : 0 ≤ A) (hm : 2 ≤ N - k)
    (hn : N / 2 ≤ N - k - 1) (hp : B * D ≤ 2 * N) :
    2 * A * B * D / (N - k) ≤ 8 * A := by
  rw [div_le_iff₀ (by linarith : 0 < N - k)]
  calc
    _ = 2 * A * (B * D) := by ring
    _ ≤ 2 * A * (4 * (N - k)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem fixed_mixed_cost (ha : 0 ≤ A) (ha' : A ≤ 1) (hm : 2 ≤ N - k)
    (hn : N / 2 ≤ N - k - 1) (hp : B * D ≤ 2 * N) :
    A ^ 2 + 2 * A * B * D / (N - k) ≤ 9 * A := by
  linarith [mixed_cost ha hm hn hp, mul_le_of_le_one_right ha ha']

theorem kernel_product (hh : H ≤ B ^ 2) (ht : T ≤ B' ^ 2) (ht₀ : 0 ≤ T)
    (hb : 0 ≤ B) (hd : 0 ≤ B') (hp : B * B' ≤ 2 * N) : H * T ≤ 4 * N ^ 2 := by
  refine (mul_le_mul hh ht ht₀ (sq_nonneg B)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hb hd) hp 2).trans_eq (by ring)

theorem denominator_lower (hn : 0 < N) (hm : N / 2 ≤ N - k - 1) :
    N ^ 2 / 4 ≤ (N - k) * (N - k - 1) := by
  rw [show N ^ 2 / 4 = N / 2 * (N / 2) by ring]
  exact mul_le_mul (by linarith) hm (by positivity) (by linarith)

theorem denominator_gap (k N : ℝ) (hk : 0 ≤ k) :
    N ^ 2 - (N - k) * (N - k - 1) ≤ (2 * k + 1) * N := by
  nlinarith [sq_nonneg k]

theorem denominator_error (hn : 0 < N) (hk : 0 ≤ k) (hm : N / 2 ≤ N - k - 1)
    (ht : 0 ≤ H) (hu : H ≤ 4 * N ^ 2) :
    H / ((N - k) * (N - k - 1)) ≤ H / N ^ 2 + 32 * ((k + 1) / N) := by
  let d := (N - k) * (N - k - 1)
  have hl : N ^ 2 / 4 ≤ d := denominator_lower hn hm
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hl
  have hg : (N ^ 2 - d) / d ≤ 8 * ((k + 1) / N) := by
    rw [div_le_iff₀ hd]
    calc
      N ^ 2 - d ≤ (2 * k + 1) * N := denominator_gap k N hk
      _ ≤ (2 * (k + 1)) * N := mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ = 8 * ((k + 1) / N) * (N ^ 2 / 4) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have h4 : H / N ^ 2 ≤ 4 := (div_le_iff₀ (by positivity : 0 < N ^ 2)).mpr hu
  rw [← sub_le_iff_le_add']
  calc
    H / d - H / N ^ 2 = H / N ^ 2 * ((N ^ 2 - d) / d) := by field_simp
    _ ≤ H / N ^ 2 * (8 * ((k + 1) / N)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ 4 * (8 * ((k + 1) / N)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

theorem linear_denominator_error (hn : 0 < N) (hk : 0 ≤ k) (hm : N / 2 ≤ N - k - 1)
    (ht : 0 ≤ H) (hu : H ≤ 8 * N) :
    H / (N - k) ≤ H / N + 16 * ((k + 1) / N) := by
  have hd : 0 < N - k := by linarith
  have hg : k / (N - k) ≤ 2 * ((k + 1) / N) := by
    rw [div_le_iff₀ hd]
    calc
      k ≤ k + 1 := by linarith
      _ = 2 * ((k + 1) / N) * (N / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← sub_le_iff_le_add']
  calc
    H / (N - k) - H / N = H / N * (k / (N - k)) := by field_simp; ring
    _ ≤ H / N * (2 * ((k + 1) / N)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ 8 * (2 * ((k + 1) / N)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr hu) (by positivity)
    _ = _ := by ring

theorem pair_error (h : Scale q N) (hk : k ≤ 3 * (momentOrder (q ^ 2) : ℝ))
    (hk₀ : 0 ≤ k) (ha : 0 ≤ A) (ha' : A ≤ q ^ 2 / 64)
    (hp : B * D ≤ 2 * N) (ht : 0 ≤ H) (hu : H ≤ 4 * N ^ 2) :
    A ^ 2 + 2 * A * B * D / (N - k) + H / ((N - k) * (N - k - 1)) ≤
      H / N ^ 2 + q ^ 2 := by
  obtain ⟨hl, hm⟩ := h.remaining hk hk₀
  have hf := fixed_mixed_cost ha (mass_one h ha') hm hl hp
  have he := denominator_error h.pos hk₀ hl ht hu
  linarith [h.ratio_small hk, sq_nonneg q]

theorem tail_allowance (h : Scale q N) {x c : ℝ} (hx : x ≤ c) :
    x + q ^ 2 + q ^ 2 * (1 + (x + q ^ 2)) ≤ x + (c + 3) * q ^ 2 := by
  have hs : q ^ 2 ≤ 1 := h.sq_le.trans (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx hs) (sq_nonneg q)]

end Papers.Paper01.Blocks
