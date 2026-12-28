module

public import Papers.Paper01.Coloring.ReserveDraw
public import Papers.Shared.Probability.HitPotential
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

variable {p r : ℕ}

theorem SizeData.small_s (h : SizeData s K k ℓ R) : s ≤ (k:ℝ)^3 := by
  have hs : 0 ≤ s := by linarith [h.large]
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg s) (h.minColors.trans h.many) 2
  rw [Real.sq_sqrt hs] at hh
  have hl : (4096:ℝ) ≤ k := by exact_mod_cast h.scale_pairs.1
  linarith only [hh,mul_le_mul_of_nonneg_right hl (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]

theorem Ground.small_ambient (h : Ground s K P W w ℓ k R) :
    (Fintype.card H:ℝ) ≤ (k:ℝ)^5 := by
  have hl : (4096:ℝ) ≤ k := by exact_mod_cast h.toSizeData.scale_pairs.1
  linarith only [h.ambient,mul_le_mul_of_nonneg_right h.toSizeData.small_s (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hl (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4]

/-- This estimate is uniform for k unbounded above. -/
theorem SizeData.exponential_margin (h : SizeData s K k ℓ R) :
    16*Real.log k+2 ≤ (k:ℝ)/R^500 := by
  have hr := h.largeR
  have hp : 0 < R := by linarith
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (by have := h.scale_pairs.1; omega)
  have hs : R^1000 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by positivity) hk.le,← pow_mul]
    exact h.separate
  have h₀ : 64*R^500 ≤ Real.sqrt k := by
    apply le_trans _ hs
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 501 ≤ 1000))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ R^500 by positivity)]
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk)
  rw [Real.log_sqrt hk.le] at hh
  have ht := mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg k)
  rw [← sq,Real.sq_sqrt hk.le] at ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (show 0 ≤ R^500 by positivity),
    Real.sqrt_nonneg k,mul_nonneg (Real.sqrt_nonneg k) (show 0 ≤ R^500 by positivity),
    pow_nonneg hp.le 500]

theorem SizeData.initial_potential (h : SizeData s K k ℓ R) {x : J → ℝ}
    (hj : (Fintype.card J:ℝ) ≤ (k:ℝ)^16) (hx : ∀ i, x i + 4*a*m ≤ -(k:ℝ)/R^500) :
    potential a m x < 1/2 := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (by have := h.scale_pairs.1; omega)
  have he : (k:ℝ)^16 = Real.exp (16*Real.log k) := by
    rw [show (16:ℝ) = ((16:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hk]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.exp_le_exp.mpr (hx i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  refine lt_of_le_of_lt (hh.trans (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le)) ?_
  rw [he,← Real.exp_add]
  apply lt_of_le_of_lt (b := Real.exp (-2))
  · rw [Real.exp_le_exp,neg_div]
    linarith only [h.exponential_margin]
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp 2))

theorem Quotas.initial_hits (hq : Quotas k p r R) (hu : R ≤ s) :
    (R^7)⁻¹*p - 2*(R^7)⁻¹*p - 0 + 4*(s^12)⁻¹*p ≤ -(k:ℝ)/R^500 := by
  have hr := hq.large
  have hp : 0 < R := by linarith
  have ho : 1 ≤ R := by linarith
  have hs : 0 < s := hp.trans_le hu
  have ha : 8*R^7 ≤ s^12 := by
    refine le_trans ?_ ((pow_le_pow_right₀ ho (by decide : 8 ≤ 12)).trans
      (pow_le_pow_left₀ hp.le hu 12))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le 7),pow_nonneg hp.le 7]
  have hh : 8*(s^12)⁻¹ ≤ (R^7)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rwa [one_mul]
  have ht : 4*R^17 ≤ R^500 := by
    apply le_trans _ (pow_le_pow_right₀ ho (by decide : 18 ≤ 500))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le 17),pow_nonneg hp.le 17]
  have hx : (k:ℝ)/R^500 ≤ (R^7)⁻¹*p/2 := by
    apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ht)
    field_simp
    linarith only [hq.pl]
  rw [neg_div]
  linarith only [hx,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg p)]

theorem Ground.hits_start (h : Ground s K P W w ℓ k R) (hq : Quotas k p r R) :
    potential (s^12)⁻¹ p (deficitScore (R^7)⁻¹ p p (fun _ : H × H => 0)) < 1/2 := by
  apply h.toSizeData.initial_potential
  · rw [Fintype.card_prod,Nat.cast_mul,← sq]
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h.small_ambient 2)
    rw [← pow_mul]
    have hh : (4096:ℝ) ≤ k := by exact_mod_cast h.toSizeData.scale_pairs.1
    exact pow_le_pow_right₀ (by linarith) (by decide)
  intro i
  simpa only [deficitScore,Nat.cast_zero] using hq.initial_hits h.upper

end Papers.Paper01.Coloring
