module

public import Papers.Paper01.KimLiu.FlexibleAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Regular
variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {R : SimpleGraph I} {U : I → Finset W}
  {X S A D : Finset V} {i : I} {x y z : V}
  {d n m k c a r t M K J Z : ℕ} {δ ε η p e γ : ℝ} {f : V → I}

variable {L : V → Finset W} {B : Finset W} {C : Finset I}

/-- The permissible density of the initial placement depends only on
    the fixed reduction and anchor parameters, never on the accuracy. -/
structure InitialRate (d M t : ℕ) (p γ : ℝ) : Prop where
  grow : M ≤ t
  twice : 2 ≤ t
  room : 8 ≤ p*t
  cap : 8*((d:ℝ)+1)*d ≤ γ*t

theorem initial_rate (d M : ℕ) (hp : 0 < p) (hγ : 0 < γ) :
    ∃ t, InitialRate d M t p γ := by
  obtain ⟨t₁,h₁⟩ := exists_nat_ge (8/p)
  obtain ⟨t₂,h₂⟩ := exists_nat_ge (8*((d:ℝ)+1)*d/γ)
  let t := M+2+t₁+t₂
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ hp]
    exact h₁.trans (Nat.cast_le.mpr (by unfold t;omega))
  rw [mul_comm γ,← div_le_iff₀ hγ]
  exact h₂.trans (Nat.cast_le.mpr (by unfold t;omega))

theorem InitialRate.order (g : InitialRate d M t p γ) (hp : 0 < p) (ht : p ≤ 1/4)
    (hη : η ≤ p/4) {s : ℕ} (hs : t*s ≤ n) (hn : t ≤ n)
    (hc : ((n-s:ℕ):ℝ) ≤ (1+η)*k*c) :
    (n:ℝ)+1 ≤ (1+p)*k*c ∧ (n:ℝ) ≤ 2*k*c := by
  have hh : (t:ℝ)*s ≤ n := by exact_mod_cast hs
  have he : s ≤ n := (Nat.le_mul_of_pos_left s (by have := g.twice;omega : 0 < t)).trans hs
  rw [Nat.cast_sub he] at hc
  have hu : 8*(s:ℝ) ≤ p*n := by
    linarith only [mul_le_mul_of_nonneg_right g.room (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_left hh hp.le]
  have hb := g.room.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hp.le)
  have hl := mul_le_mul_of_nonneg_right hη (show 0 ≤ (k:ℝ)*c by positivity)
  have hx : (n:ℝ) ≤ 2*k*c := by
    linarith only [hc,hu,hl,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (k:ℝ)*c by positivity),
      (show 0 ≤ (k:ℝ)*c by positivity)]
  exact ⟨by linarith only [hc,hu,hb,hl,mul_le_mul_of_nonneg_left hx hp.le],hx⟩

theorem InitialRate.load (g : InitialRate d M t p γ) (hγ : 0 < γ) (hd : H.maxDegree ≤ d)
    (hs : t*S.card ≤ n) (hn : (n:ℝ) ≤ 2*k*c) :
    4*((d:ℝ)+1)*(anchors H S).card ≤ γ*k*c := by
  have hh : (t:ℝ)*S.card ≤ n := by exact_mod_cast hs
  have he : ((anchors H S).card:ℝ) ≤ S.card*(d:ℝ) := by exact_mod_cast anchors_size hd S
  linarith only [mul_le_mul_of_nonneg_right g.cap (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_left (hh.trans hn) hγ.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (d:ℝ)+1 by positivity)]

end Papers.Paper01.KimLiu
