module

public import Papers.Paper01.Coloring.PairPalette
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

structure Quotas (k p r : ℕ) (R : ℝ) : Prop where
  large : 64 ≤ R
  pl : (k:ℝ) ≤ 2*R^10*p
  pu : R^10*(p:ℝ) ≤ k
  rl : (p:ℝ) ≤ 2*R^10*r
  ru : R^10*(r:ℝ) ≤ p
  last : R^10 ≤ r

theorem quota_floor (hr : 64 ≤ R) (hk : 2*R^10 ≤ (k:ℝ)) :
    (k:ℝ) ≤ 2*R^10*⌊(k:ℝ)/R^10⌋₊ ∧ R^10*⌊(k:ℝ)/R^10⌋₊ ≤ k := by
  have hp : 0 < R := by linarith
  have h := Nat.lt_floor_add_one ((k:ℝ)/R^10)
  rw [div_lt_iff₀ (by positivity)] at h
  have hf := Nat.floor_le (show 0 ≤ (k:ℝ)/R^10 by positivity)
  rw [le_div_iff₀ (by positivity)] at hf
  constructor <;> linarith

theorem SizeData.quotas (h : SizeData s K k ℓ R) :
    ∃ p r, Quotas k p r R := by
  have hr := h.largeR
  have hp : 0 < R := by linarith
  have ho : 1 ≤ R := by linarith
  have h1 : 4*R^30 ≤ (k:ℝ) := by
    apply le_trans _ ((pow_le_pow_right₀ ho (by decide : 31 ≤ 2000)).trans h.separate)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (show 4 ≤ R by linarith)
      (by positivity : 0 ≤ R^30)]
  let p := ⌊(k:ℝ)/R^10⌋₊
  obtain ⟨hpl,hpu⟩ := quota_floor hr (k := k) (by
    linarith only [h1,pow_le_pow_right₀ ho (by decide : 10 ≤ 30),pow_nonneg hp.le 10])
  have h2 : 2*R^20 ≤ (p:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*R^10 by positivity)
    exact le_trans (by linarith only [h1]) hpl
  obtain ⟨hrl,hru⟩ := quota_floor hr (k := p) (by
    linarith only [h2,pow_le_pow_right₀ ho (by decide : 10 ≤ 20)])
  refine ⟨p,_,hr,hpl,hpu,hrl,hru,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*R^10 by positivity)
  exact le_trans (by linarith only [h2]) hrl

theorem Quotas.facts (h : Quotas k p r R) (hl : 3 ≤ ℓ) (hu : (ℓ:ℝ) ≤ R) :
    0 < ℓ*r ∧ (ℓ:ℝ)*r < (R^7)⁻¹*p ∧ (R^7)⁻¹*(p:ℝ) ≤ p ∧ 2*p ≤ k ∧
      (k:ℝ) ≤ 4*R^20*r := by
  have hr := h.large
  have ho : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have h₁ := h.last
  have h₂ : 0 < (r:ℝ) := (by positivity : 0 < R^10).trans_le h₁
  refine ⟨Nat.mul_pos (by omega) (Nat.cast_pos.mp h₂),?_,?_,?_,?_⟩
  · rw [← div_eq_inv_mul,lt_div_iff₀ (by positivity)]
    have hh := mul_lt_mul_of_pos_right
      ((show R < R^3 by nlinarith [pow_le_pow_right₀ ho (by decide : 2 ≤ 3)]) :
        R < R^3) (show 0 < R^7*r by positivity)
    linarith only [h.ru,hh,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ R^7*r)]
  · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ ho))
  · have ht : 2 ≤ R^10 := (show 2 ≤ R by linarith).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ ho (by decide : 1 ≤ 10))
    exact_mod_cast (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg p)).trans h.pu
  · linarith only [h.pl,mul_le_mul_of_nonneg_left h.rl (by positivity : 0 ≤ R^10)]

theorem Quotas.allowance (h : Quotas k p r R) :
    R*(p:ℝ)+R*(R^6)⁻¹*k ≤ R⁻¹/4*k := by
  have hr := h.large
  have hp : 0 < R := by linarith
  have ho : 1 ≤ R := by linarith
  have hh : 8*R^2 ≤ R^6 := by
    apply le_trans _ (pow_le_pow_right₀ ho (by decide : 3 ≤ 6))
    rw [show R^3 = R*R^2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ha := mul_le_mul_of_nonneg_right (hh.trans
    (pow_le_pow_right₀ ho (by decide : 6 ≤ 10))) (Nat.cast_nonneg (α := ℝ) p)
  have h₁ : R*(p:ℝ) ≤ R⁻¹/8*k := by
    field_simp
    linarith only [ha,h.pu]
  have h₂ : R*(R^6)⁻¹ ≤ R⁻¹/8 := by
    have hx : 8 ≤ R^4 := (show 8 ≤ R by linarith).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ ho (by decide : 1 ≤ 4))
    field_simp
    exact hx
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg k)]

omit [Fintype H] in
theorem Quotas.available (h : Quotas k p r R) (hu : (ℓ:ℝ) ≤ R) (hl : 3 ≤ ℓ)
    (hw : ℓ*k ≤ S.card + ℓ*p) :
    (((ℓ-1:ℕ):ℝ)) * ((1+(R^6)⁻¹)*k)+(1-R⁻¹/4)*k ≤ S.card := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr hw
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hh
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hd : 0 < R := by linarith [h.large]
  have ht := mul_le_mul_of_nonneg_right (show (ℓ:ℝ)-1 ≤ R by linarith)
    (show 0 ≤ (R^6)⁻¹*k by positivity)
  linarith only [hh,h.allowance,ht,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p)]

end Papers.Paper01.Coloring
