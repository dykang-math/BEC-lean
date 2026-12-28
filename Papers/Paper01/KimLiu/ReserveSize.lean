module

public import Papers.Paper01.KimLiu.ReserveRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

variable [Fintype V] [DecidableRel H.Adj]

variable [Fintype W] {L : ℕ} {R' : J → Finset W}

/-- A fixed inverse coverage ratio depending only on the guest degree. -/
def inverseRate (d : ℕ) := 4 * (2*(4*(d+1)))^(d+1)

theorem Dense.spacious [DecidableRel G.Adj] (hn : 4*(d+1) ≤ Fintype.card W)
    (hd : Dense d (Fintype.card W) G)
    (hb : 4*(d+1)*L ≤ Fintype.card W) :
    Spacious G d L (Fintype.card W/(4*(d+1))) (2*(4*(d+1))) := by
  let n := Fintype.card W
  let m := (n+1)/(d+1)
  let l := n/(4*(d+1))
  have hl : 4*(d+1)*l ≤ n := Nat.mul_div_le _ _
  have hm : (d+1)*m ≤ n+1 := Nat.mul_div_le _ _
  apply spacious_of_miss (Nat.div_pos hn (by positivity))
    (double_div (by omega) hn) _ (hd.missing rfl)
  change L + d*m + l ≤ n
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
  have h' := Nat.mul_le_mul_left d hm
  rw [mul_add d,mul_one] at h'
  rw [mul_add,mul_add,mul_left_comm (d+1) d m,add_mul (a:=d) (b:=1) (c:=n),one_mul]
  rw [mul_assoc] at hl hb
  change 4*(d+1) ≤ n at hn
  change 4*((d+1)*L) ≤ n at hb
  omega

/-- The inverse rate pays for all d+1 sequential choices, including the center. -/
theorem inverse_rate_bounds (d : ℕ) :
    let K := 2*(4*(d+1))
    let ρ := 1/(inverseRate d:ℝ)
    0 < ρ ∧ 4*ρ ≤ 1 ∧ (K:ℝ)^(d+1)*(4*ρ) ≤ 1 := by
  intro K ρ
  have h₀ : 1 ≤ K := by unfold K;omega
  have h₁ : 1 ≤ (K:ℝ)^(d+1) := one_le_pow₀ (by exact_mod_cast h₀)
  have he : (inverseRate d:ℝ) = 4*(K:ℝ)^(d+1) := by
    change ((4*K^(d+1):ℕ):ℝ) = _
    push_cast
    rfl
  unfold ρ
  rw [he]
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

/-- The preset part may be made as small as desired. The inverse coverage
    constant is then fixed before the graph size and both graphs. -/
theorem reserve_sizes (d Z M : ℕ) :
    ∃ R A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀, ∀ F : ℕ, n ≤ Z*F →
      let r := n/R
      let ρ := 1/(inverseRate d:ℝ)
      4*(d+1) ≤ n ∧ 4*(d+1)*((d+1)*r) ≤ n ∧ M*((d+1)*r) ≤ n ∧
      (d+1)*r*(d+1)^2 < F ∧ n ≤ A*(r/inverseRate d) ∧
      ((n+n*(n+1)^(d+1):ℕ):ℝ) ≤ Real.exp (ρ/2^2*(r*ρ)) := by
  let E := inverseRate d
  have he : 0 < E := by unfold E inverseRate;positivity
  let ρ := 1/(E:ℝ)
  have hρ : 0 < ρ := by unfold ρ;positivity
  let R := 1 + 4*(d+1)*(d+1) + M*(d+1) + Z*((d+1)*(d+1)^2)
  have hr : 0 < R := by unfold R;positivity
  obtain ⟨N,hN⟩ := Greedy.polynomial_requests (d+1) (2*R) (by positivity : 0 < ρ/2^2*ρ)
  refine ⟨R,2*R*(2*E),4*(d+1)+R*(N+E),by positivity,?_⟩
  intro n hn F hF r ρ'
  have hr₀ : N+E ≤ r := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm];omega)
  have hr₁ := Nat.mul_div_le n R
  change R*r ≤ n at hr₁
  have h₂ := double_div hr (show R ≤ n by have := Nat.le_mul_of_pos_right R (show 0 < N+E by omega);omega)
  change n ≤ 2*R*r at h₂
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 4*(d+1)*(d+1) ≤ R by unfold R;omega)).trans hr₁
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show M*(d+1) ≤ R by unfold R;omega)).trans hr₁
  · apply lt_of_not_ge
    intro h
    have hh := (hF.trans (Nat.mul_le_mul_left _ h))
    rw [mul_right_comm (d+1) r,← mul_assoc] at hh
    have hlt := Nat.mul_lt_mul_of_pos_right
      (show Z*((d+1)*(d+1)^2) < R by unfold R;omega) (show 0 < r by omega)
    omega
  · rw [mul_assoc (2*R)]
    exact h₂.trans (Nat.mul_le_mul_left _ (double_div he (by omega)))
  have hh := hN r (by omega) n h₂
  rw [mul_right_comm,mul_assoc] at hh
  exact hh

end Papers.Paper01.KimLiu
