module

public import Papers.Paper01.KimLiu.CliqueSelection
public import Papers.Shared.Analysis.PolynomialCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- All parameters except the actual order and the two error counters are
    fixed in advance. -/
structure Rates (t Z R K n₀ : ℕ) (ρ : ℝ) : Prop where
  degree : 3 ≤ t
  sides : 0 < Z
  scale : R = 4*(8*Z)
  length : 8*Z*(2*t) ≤ K
  fraction : (t:ℝ) ≤ K*ρ
  rate : 0 < ρ
  unit : ρ ≤ 1
  tolerance : 5*(t:ℝ)^2*ρ + 2*ρ ≤ centerRate t R (t*R)
  tests : ∀ n m : ℕ, n₀ ≤ n → m ≤ t*(2*K)*n →
    ((m+m*(m+1)^t : ℕ):ℝ) ≤ Real.exp (ρ/((t:ℝ)+3)^2 * (n*ρ))

variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

variable {Q : Finset (Marked W)} {b' : Marked W} {ρ γ : ℝ}

variable {Z H' n₀ : ℕ}

theorem rates_exist (ht : 3 ≤ t) (hZ : 0 < Z) :
    ∃ (R K n₀ : ℕ) (ρ : ℝ), Rates t Z R K n₀ ρ := by
  let R := 4*(8*Z)
  have hR : 0 < R := by unfold R; positivity
  let γ := centerRate t R (t*R)
  have hp : 0 < γ := centerRate_pos _ _ (Nat.mul_pos (by omega) hR)
  have hu : γ ≤ 1 := centerRate_le hR (by omega)
  let ρ := γ/(5*(t:ℝ)^2+2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hγ : 5*(t:ℝ)^2*ρ + 2*ρ = γ := by
    rw [← add_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have hle : ρ ≤ 1 := by
    linarith [show 0 ≤ 5*(t:ℝ)^2*ρ by positivity]
  obtain ⟨u,hu⟩ := exists_nat_gt ((t:ℝ)/ρ)
  let K := max u (8*Z*(2*t))
  have hK : (t:ℝ) ≤ K*ρ := (div_le_iff₀ hρ).mp
    (hu.le.trans (by exact_mod_cast (le_max_left _ _ : u ≤ K)))
  obtain ⟨n₀,h₀⟩ := Greedy.polynomial_requests t (t*(2*K))
    (show 0 < ρ/((t:ℝ)+3)^2 * ρ by positivity)
  refine ⟨R,K,n₀,ρ,ht,hZ,rfl,le_max_right _ _,hK,hρ,hle,hγ.le,
    fun n m hn hm => ?_⟩
  rw [mul_comm (n:ℝ),← mul_assoc]
  exact h₀ n hn m hm

variable (r₀ : Rates t Z R K n₀ ρ)
include r₀

theorem Rates.sizes (hn : n = N/K) (hl : l = N/(8*Z)) (hp : 0 < n)
    (hh : (h:ℝ) ≤ n*ρ) (hz : N ≤ Z*z) :
    0 < l ∧ 4*l ≤ z ∧ 4*l ≤ N ∧ N+h ≤ R*l ∧ n < N ∧
    t*(N+h) + t*n ≤ t*N + l ∧ ((t*n:ℕ):ℝ) ≤ (N+h:ℕ)*ρ ∧ t*N ≤ t*(2*K)*n := by
  have hZ := r₀.sides
  have ht := r₀.degree
  have hk := r₀.length
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hs : K*n ≤ N ∧ N < K*(n+1) := by
    rw [hn]
    exact ⟨Nat.mul_div_le _ _,by rw [mul_comm];exact (Nat.div_lt_iff_lt_mul hk').mp (by omega)⟩
  have he : (8*Z)*l ≤ N ∧ N < (8*Z)*(l+1) := by
    rw [hl]
    exact ⟨Nat.mul_div_le _ _,by rw [mul_comm];exact
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*Z)).mp (by omega)⟩
  have hsmall : 2*t*n ≤ l := by
    rw [hl,Nat.le_div_iff_mul_le (by positivity),mul_comm,← mul_assoc]
    exact (Nat.mul_le_mul_right n hk).trans hs.1
  have h₁ := Nat.mul_le_mul_right n ht
  rw [mul_assoc 2 t n] at hsmall
  have h₂ : h ≤ n := by
    have := hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) r₀.unit)
    exact_mod_cast this
  have h₃ := Nat.mul_le_mul_left t h₂
  have hu : 8*l ≤ N := (Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right 8 hZ)).trans he.1
  have h₄ : N ≤ 2*((8*Z)*l) := by
    have := Nat.mul_le_mul_left (8*Z) (show l+1 ≤ 2*l by omega)
    rw [mul_left_comm] at this
    omega
  refine ⟨by omega,?_,by omega,?_,by omega,?_,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_left (show Z*(4*l) ≤ Z*z by
      rw [mul_left_comm]
      have := he.1.trans hz
      rw [mul_assoc] at this
      omega) hZ
  · rw [r₀.scale,mul_assoc]
    omega
  · rw [mul_add]
    omega
  · have hh' := Nat.cast_le (α:=ℝ) |>.mpr (hs.1.trans (Nat.le_add_right N h))
    rw [Nat.cast_mul] at hh' ⊢
    exact (mul_le_mul_of_nonneg_right r₀.fraction (Nat.cast_nonneg _)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hh' r₀.rate.le)
  · rw [mul_assoc t]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left K (show n+1 ≤ 2*n by omega)
    rw [mul_left_comm,← mul_assoc] at this
    omega

end Papers.Paper01.KimLiu
