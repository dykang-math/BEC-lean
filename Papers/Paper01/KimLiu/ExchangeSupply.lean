module

public import Papers.Paper01.KimLiu.CliqueParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Exchange supply and residual degree slack in the same family. -/
structure Supply {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]
    (B : Finset W) (t N e : ℕ) (Q : Finset (Marked W)) : Prop where
  fleet : Fleet G B t Q
  small : Q.card < N
  degree : ∀ y ∈ B, miss G y (B \ taken Q) ≤ (N-Q.card)+e
  ready : ∀ v ∈ B, ∀ T ⊆ B, T.card < t →
    t^2*e ≤ (Q.filter fun b => b.Fits G v T).card


variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

variable {Q : Finset (Marked W)} {b' : Marked W} {ρ γ : ℝ}

variable {Z H' n₀ : ℕ}

theorem residual_errors {u j : ℕ} (hn : n < N) (hu : u+j ≤ N+h)
    (hl : (n:ℝ)*(((u+j:ℕ):ℝ)/(N+h:ℕ) - 3*ρ) ≤ j) :
    u ≤ N-n + (h + ⌈3*(n:ℝ)*ρ⌉₊) := by
  have hn' : (n:ℝ) < N := by exact_mod_cast hn
  have h₁ : (u:ℝ) + j ≤ (N:ℝ)+h := by exact_mod_cast hu
  have h₂ : (n:ℝ) ≤ N+h := by linarith [Nat.cast_nonneg (α:=ℝ) h]
  have hh := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₂)
  push_cast at hl
  have hpos : 0 < (N:ℝ) + h := by linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) h]
  have h₃ := mul_le_mul_of_nonneg_left hl hpos.le
  field_simp at h₃
  have h₄ : (u:ℝ) ≤ N - (n:ℝ) + (h + 3*n*ρ) := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hh,h₃]
  have h₅ := h₄.trans (add_le_add_right
    (add_le_add_right (Nat.le_ceil (3*(n:ℝ)*ρ)) (h:ℝ)) ((N:ℝ) - n))
  exact_mod_cast (by rw [← Nat.cast_sub hn.le] at h₅; exact h₅ :
    (u:ℝ) ≤ (↑(N-n:ℕ):ℝ) + (h + (⌈3*(n:ℝ)*ρ⌉₊:ℝ)))

theorem swap_errors {u : ℕ} (hh : (h:ℝ) ≤ n*ρ) (hp : 1 ≤ h)
    (ht : 5*(t:ℝ)^2*ρ+2*ρ ≤ γ) (hu : (n:ℝ)*(γ-2*ρ) ≤ u) :
    t^2*(h + ⌈3*(n:ℝ)*ρ⌉₊) ≤ u := by
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hp
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 3*(n:ℝ)*ρ by linarith)
  have h₃ : (h:ℝ) + ⌈3*(n:ℝ)*ρ⌉₊ ≤ 5*n*ρ := by linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (t:ℝ))
  have h₅ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)
  exact_mod_cast (show (t:ℝ)^2*(h + (⌈3*(n:ℝ)*ρ⌉₊:ℝ)) ≤ u by linarith only [hu,h₄,h₅])

theorem Rates.supply (r₀ : Rates t Z R K n₀ ρ) (hn : n = N/K) (hp : 1 ≤ h)
    (h₀ : n₀ ≤ n) (hh : (h:ℝ) ≤ n*ρ) (hz : N ≤ Z*z) (hc : B.card = t*N)
    (hd : ∀ x ∈ B, miss G x B ≤ N+h) (hr : Robust G (N+h) z B) :
    ∃ Q e, Supply G B t N e Q := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro h'; simp [h'] at hh; omega)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := r₀.sizes hn rfl hpos hh hz
  have hcap : Capacity G B t (N+h) (N/(8*Z)) R n ρ := by
    refine ⟨r₀.degree,h₁,by omega,h₄,r₀.rate,r₀.unit,?_,?_,h₇,hd,
      hr.inherit (Finset.Subset.refl _) h₂ (by omega)⟩
    · rw [hc]; exact Nat.mul_le_mul_left _ (by omega)
    rw [hc]; exact h₆
  have hlim := (Nat.cast_le (α:=ℝ)).mpr (checks_card B t)
  obtain ⟨Q,fq,hq,hdeg,hcover⟩ := hcap.choose (hlim.trans
    (r₀.tests n B.card h₀ (by rw [hc];exact h₈)))
  refine ⟨Q,h + ⌈3*(n:ℝ)*ρ⌉₊,fq,by omega,fun y hy => ?_,fun v hv T hT ht =>
    swap_errors hh hp r₀.tolerance (hcover v hv T hT ht)⟩
  have he := miss_add G y (show Disjoint (B \ taken Q) (taken Q) from Finset.sdiff_disjoint)
  rw [Finset.sdiff_union_of_subset fq.subset] at he
  rw [hq]
  apply residual_errors h₅ (he.le.trans (hd y hy))
  rw [he]
  exact hdeg y hy

/-- Choose the threshold before the host and before both error parameters. -/
theorem exchange_supply (ht : 3 ≤ t) (hZ : 0 < Z) :
    ∃ C : ℕ, ∀ (W : Type) (G : SimpleGraph W) [DecidableRel G.Adj]
      (B : Finset W) (N h z : ℕ), 1 ≤ h → C*h ≤ N → N ≤ Z*z →
      B.card = t*N → (∀ x ∈ B, miss G x B ≤ N+h) → Robust G (N+h) z B →
      ∃ Q e, Supply G B t N e Q := by
  obtain ⟨R,K,n₀,ρ,r⟩ := rates_exist ht hZ
  obtain ⟨H,hH⟩ := exists_nat_gt (1/ρ)
  have hpos := r.rate
  have hp : 0 < K := lt_of_lt_of_le (by positivity) r.length
  refine ⟨K*(n₀+H),?_⟩
  intro W G _ B N h z hh hN hz hc hd hr
  have h₁ : (n₀+H)*h ≤ N/K := by
    rw [Nat.le_div_iff_mul_le hp,mul_comm,← mul_assoc]
    exact hN
  rw [add_mul] at h₁
  have h₂ := Nat.le_mul_of_pos_right n₀ hh
  refine r.supply rfl hh (by omega) ?_ hz hc hd hr
  have h₃ := (div_lt_iff₀ hpos).mp hH
  have h₄ : (H:ℝ)*h ≤ (↑(N/K:ℕ):ℝ) := by exact_mod_cast (show H*h ≤ N/K by omega)
  linarith only [mul_le_mul_of_nonneg_right h₄ hpos.le,
    mul_le_mul_of_nonneg_left h₃.le (Nat.cast_nonneg (α:=ℝ) h)]

end Papers.Paper01.KimLiu
