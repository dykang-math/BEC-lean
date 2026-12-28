module

public import Papers.Shared.Analysis.CoinExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Greedy

open scoped Classical

variable {X I : Type*} {J : Finset I} {a B ρ τ : ℝ} {n k : ℕ}
  {P : Finset X → Prop} {b : I → ℝ} {g : X → I → ℝ}

/-- The loss below the linear term absorbs the Taylor error. -/
theorem exp_under_linear (hρ : 0 < ρ) (hB : ρ ≤ B) (ha : |a-ρ| ≤ B) :
    Real.exp (ρ/B^2 * (a-ρ)) ≤ 1 + ρ/B^2 * a := by
  have hp := hρ.trans_le hB
  have h : |ρ/B^2 * (a-ρ)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < ρ/B^2)]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,sq B]
      exact mul_le_mul_of_nonneg_right hB hp.le)
  have hs : (ρ/B^2 * (a-ρ))^2 ≤ ρ/B^2 * ρ := by
    rw [mul_pow]
    have hh : (a-ρ)^2 ≤ B^2 := sq_le_sq.mpr (by rwa [abs_of_pos hp])
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
      (le_of_eq (by field_simp))
  exact (Coins.exp_quadratic h).trans (by linarith only [hs])

/-- A state-dependent rule serving every nonnegative linear objective.
    The available choices may depend on all earlier choices. -/
def Rule {X I : Type*} (P : Finset X → Prop) (n : ℕ) (J : Finset I)
    (b : I → ℝ) (g : X → I → ℝ) (ρ B : ℝ) : Prop :=
  ∀ A, P A → A.card < n → ∀ p : I → ℝ, (∀ i ∈ J, 0 ≤ p i) →
    ∃ x ∉ A, P (insert x A) ∧ (∀ i ∈ J, |b i - g x i - ρ| ≤ B) ∧
      (∑ i ∈ J, p i * b i) ≤ ∑ i ∈ J, p i * g x i

def penalty {X I : Type*} (b : I → ℝ) (g : X → I → ℝ) (ρ B : ℝ)
    (A : Finset X) (i : I) := Real.exp (ρ/B^2 * (A.card*(b i-ρ) - ∑ x ∈ A, g x i))

theorem penalty_step (hρ : 0 < ρ) (hB : ρ ≤ B)
    {A : Finset X} {x : X} (hx : x ∉ A)
    (hs : ∀ i ∈ J, |b i - g x i - ρ| ≤ B)
    (hg : (∑ i ∈ J, penalty b g ρ B A i * b i) ≤ ∑ i ∈ J, penalty b g ρ B A i * g x i) :
    ∑ i ∈ J, penalty b g ρ B (insert x A) i ≤ ∑ i ∈ J, penalty b g ρ B A i := by
  let p := penalty b g ρ B A
  have ht (i) (hi : i ∈ J) : penalty b g ρ B (insert x A) i ≤
      p i + ρ/B^2*(p i*b i - p i*g x i) := by
    have h₁ : penalty b g ρ B (insert x A) i =
        p i * Real.exp (ρ/B^2 * (b i-g x i-ρ)) := by
      unfold p penalty
      rw [← Real.exp_add, Finset.card_insert_of_notMem hx, Finset.sum_insert hx,
        Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [h₁]
    exact (mul_le_mul_of_nonneg_left (exp_under_linear hρ hB (hs i hi))
      (show 0 ≤ p i from (Real.exp_pos _).le)).trans (le_of_eq (by ring))
  apply (Finset.sum_le_sum ht).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hg))

theorem Rule.bounded (h : Rule P n J b g ρ B) (h₀ : P ∅)
    (hρ : 0 < ρ) (hB : ρ ≤ B) (hk : k ≤ n) :
    ∃ A, P A ∧ A.card = k ∧ ∑ i ∈ J, penalty b g ρ B A i ≤ J.card := by
  induction k with
  | zero => exact ⟨∅,h₀,rfl,by simp [penalty]⟩
  | succ k ih =>
    obtain ⟨A,hA,ha,hs⟩ := ih (by omega)
    obtain ⟨x,hx,hx',hlim,hw⟩ := h A hA (by omega) (penalty b g ρ B A)
      fun _ _ => (Real.exp_pos _).le
    exact ⟨_,hx',by rw [Finset.card_insert_of_notMem hx,ha],
      (penalty_step hρ hB hx hlim hw).trans hs⟩

/-- A deterministic exponential-potential argument for simultaneous demands. -/
theorem Rule.simultaneous (h : Rule P n J b g ρ B) (h₀ : P ∅)
    (hρ : 0 < ρ) (hB : ρ ≤ B)
    (hsize : (J.card:ℝ) ≤ Real.exp (ρ/B^2 * (n*ρ))) :
    ∃ A, P A ∧ A.card = n ∧ ∀ i ∈ J, (n:ℝ)*(b i-2*ρ) ≤ ∑ x ∈ A, g x i := by
  obtain ⟨A,hA,ha,hs⟩ := h.bounded h₀ hρ hB (le_refl n)
  refine ⟨A,hA,ha,fun i hi => ?_⟩
  have hh := (Finset.single_le_sum (f := penalty b g ρ B A)
    (fun _ _ => (Real.exp_pos _).le) hi).trans (hs.trans hsize)
  have hp := hρ.trans_le hB
  have he := le_of_mul_le_mul_left (Real.exp_le_exp.mp hh)
    (show 0 < ρ/B^2 by positivity)
  rw [ha] at he
  linarith only [he]

end Papers.Shared.Greedy
