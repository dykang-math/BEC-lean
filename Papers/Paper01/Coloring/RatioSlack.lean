module

public import Papers.Paper01.Coloring.MainDraws
import Mathlib.Tactic.FieldSimp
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

open Blocks
variable {Q : ℝ} {b : ℕ → ℝ} {μ : Law (Fin ℓ → H)} {p q r j : ℕ}

  {u : V → ℕ}

theorem quota_gaps (hr : 64 ≤ R) :
    20*(R^10)⁻¹ ≤ (R^6)⁻¹ ∧ (R^6)⁻¹ ≤ 1/(2*R) ∧ 1/(2*R) ≤ 1/64 := by
  have hp : 0 < R := by linarith
  have ho : 1 ≤ R := by linarith
  refine ⟨?_,?_,?_⟩
  · have hh : 20 ≤ R^4 := (show 20 ≤ R by linarith).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ ho (by decide : 1 ≤ 4))
    field_simp
    exact hh
  · rw [one_div]
    exact inv_anti₀ (by positivity) ((show 2*R ≤ R^2 by nlinarith).trans
      (pow_le_pow_right₀ ho (by decide : 2 ≤ 6)))
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem ratio_slack {a u b x d v : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4)
    (hc : 0 ≤ u) (hu : u+20*a ≤ b)
    (hv : 0 ≤ v) (hx : x ≤ u*v) (hd : (1-4*a)*v ≤ d) (hp : 0 < d) :
    x/d + a ≤ b := by
  rw [← le_sub_iff_add_le,div_le_iff₀ hp]
  refine hx.trans ?_
  have ht : u ≤ (b-a)*(1-4*a) := by
    linarith only [hu,ha,sq_nonneg a,mul_le_mul_of_nonneg_left hb ha]
  exact (mul_le_mul_of_nonneg_right ht hv).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hd (by linarith)))

theorem Quotas.denominators (h : Quotas k p r R) (hq : q = k-p+r) :
    (1-4*(R^10)⁻¹)*k ≤ (q:ℝ) ∧
    (1-4*(R^10)⁻¹)*(k:ℝ)^2 ≤ (q:ℝ)*(q-1) := by
  have hr := h.large
  have ho : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hh : (1:ℝ) ≤ p :=
    (one_le_pow₀ ho (n := 10)).trans ((le_mul_of_one_le_right (by positivity) <|
      (one_le_pow₀ ho (n := 10)).trans h.last).trans h.ru)
  have ht : (p:ℝ) ≤ (R^10)⁻¹*k := by
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact h.pu
  have hu : (k:ℝ) ≤ q+p := by
    exact_mod_cast (show k ≤ q+p by omega)
  have hd : (1-2*(R^10)⁻¹)*k ≤ (q:ℝ)-1 := by linarith only [ht,hu,hh]
  have ha : 0 ≤ (R^10)⁻¹*(k:ℝ) := by positivity
  have hs : 0 ≤ (1-2*(R^10)⁻¹)*k := by
    obtain ⟨h₁,h₂,h₃⟩ := quota_gaps hr
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine ⟨by linarith only [hd,ha],?_⟩
  have hlow : (1-4*(R^10)⁻¹)*(k:ℝ)^2 ≤ ((1-2*(R^10)⁻¹)*k)^2 := by
    linarith only [sq_nonneg ((R^10)⁻¹*(k:ℝ))]
  rw [sq ((1-2*(R^10)⁻¹)*k)] at hlow
  exact hlow.trans (mul_le_mul (by linarith) hd hs (Nat.cast_nonneg _))

theorem initial_cost_margin {x : ℝ} (hr : 64 ≤ R) (hj : j ≤ k) (hx : x + (R^10)⁻¹ ≤ a) :
    (k:ℝ)/R^120 * (x-a) + 4*((R^96)⁻¹)^2*j ≤ -(k:ℝ)/R^500 := by
  have hp : 0 < R := by linarith
  have ho : 1 ≤ R := by linarith
  have hf : 5*(R^192)⁻¹ ≤ (R^130)⁻¹ := by
    have hh : 5 ≤ R^62 := (show 5 ≤ R by linarith).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ ho (by decide : 1 ≤ 62))
    field_simp
    exact hh
  have ht := inv_anti₀ (by positivity) (pow_le_pow_right₀ ho (by decide : 192 ≤ 500))
  have hh := mul_le_mul_of_nonneg_left (show x-a ≤ -(R^10)⁻¹ by linarith only [hx])
    (by positivity : 0 ≤ (k:ℝ)/R^120)
  rw [mul_neg,← div_eq_mul_inv,div_div,← pow_add] at hh
  rw [inv_pow,← pow_mul,neg_div]
  simp only [div_eq_mul_inv,show 120+10 = (130:ℕ) from rfl,show 96*2 = (192:ℕ) from rfl] at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity : 0 ≤ (R^192)⁻¹)]

end Papers.Paper01.Coloring
