module

public import Papers.Paper01.KimLiu.BalanceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

variable [Nonempty I] {s p a l : ℕ}

variable {J M Z F : ℕ}

theorem sample_errors (k d r : ℕ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ e : ℝ, 0 ≤ e ∧ sampleCost n k d ≤ e^2 ∧
      ((k:ℝ)+2)*e ≤ δ*n ∧ (k:ℝ)^2*drift k d r ≤ δ*n := by
  let u := δ/((k:ℝ)+2)
  have hu : 0 < u := by unfold u;positivity
  let c := ((2:ℝ)^k+k)*((d:ℝ)+1)^4
  obtain ⟨N₁,h₁⟩ := exists_nat_ge (c/u^2)
  obtain ⟨N₂,h₂⟩ := exists_nat_ge ((k:ℝ)^2*drift k d r/δ)
  refine ⟨N₁+N₂,fun n hn => ⟨u*n,by positivity,?_,?_,?_⟩⟩
  · have hl := (div_le_iff₀ (show 0 < u^2 by positivity)).mp
      (h₁.trans (Nat.cast_le.mpr (show N₁ ≤ n by omega)))
    apply le_trans (b := c*n)
    · exact le_of_eq (by unfold sampleCost c;ring)
    apply (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans_eq
    ring
  · rw [← mul_assoc]
    unfold u
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [mul_comm δ]
  exact (div_le_iff₀ hδ).mp (h₂.trans (Nat.cast_le.mpr (show N₂ ≤ n by omega)))

theorem BalanceScale.budget (b : BalanceScale d Z J M r δ) (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s, M*s ≤ n → ∃ e, BalanceBudget n k d r s (n/J) e δ := by
  obtain ⟨N,hN⟩ := sample_errors k d r b.pos
  refine ⟨J+N,?_⟩
  intro n hn s hs
  obtain ⟨e,he,he',hu,hv⟩ := hN n (by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := b.center;omega)
  have hl : (k:ℝ)*drift k d r ≤ δ*n :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hk' (by decide : (2:ℕ) ≠ 0))
      (Nat.cast_nonneg _)).trans hv
  refine ⟨e,⟨he,he',?_⟩,b.mass hs,?_⟩
  · linarith only [hu,hl,b.initial_cost hs,b.center_gain (show J ≤ n by omega),
      mul_le_mul_of_nonneg_left b.ranks hn'.le]
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hu,hv,he,hn',mul_le_mul_of_nonneg_right b.tiny hn'.le]

end Papers.Paper01.KimLiu
