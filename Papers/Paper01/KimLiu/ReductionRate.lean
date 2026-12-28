module

public import Papers.Paper01.KimLiu.FlexibleHom
public import Papers.Shared.GraphTheory.RegularDiscrepancy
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

/-- The density threshold p is fixed before the final embedding accuracy. -/
structure ReductionRate (d : ℕ) (δ p : ℝ) : Prop where
  degree : 0 < d
  delta : 0 < δ
  tiny : δ ≤ 1/2
  pos : 0 < p
  small : p ≤ 1/4
  reserve : 6*((d:ℝ)+1)^2*p ≤ δ

def clusterMiss (d k : ℕ) (p : ℝ) :=
  ⌈(1+5*((d:ℝ)+1)*p)*k/((d:ℝ)+1)⌉₊

theorem reduction_rate (hd : 0 < d) (hδ : 0 < δ) (ht : δ ≤ 1/2) :
    ∃ p, ReductionRate d δ p := by
  let p := min (1/4:ℝ) (δ/(6*((d:ℝ)+1)^2))
  refine ⟨p,hd,hδ,ht,by unfold p;positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

theorem clusterMiss_lower (d k : ℕ) (p : ℝ) :
    (1+5*((d:ℝ)+1)*p)*k ≤ ((d:ℝ)+1)*clusterMiss d k p := by
  rw [mul_comm ((d:ℝ)+1) (clusterMiss d k p:ℝ),← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem ReductionRate.range (h : ReductionRate d δ p) (hk : 1 ≤ p*k) :
    ClusterRange d k (clusterMiss d k p) δ := by
  let u := clusterMiss d k p
  have hp := h.pos
  have hu : (k:ℝ) ≤ ((d:ℝ)+1)*u :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right
      (show 0 ≤ 5*((d:ℝ)+1)*p by positivity))).trans (clusterMiss_lower _ _ _)
  have hl : k ≤ (d+1)*u := by exact_mod_cast hu
  have hb : 0 < u := by
    by_contra! e
    rw [show u = 0 by omega,mul_zero] at hl
    rw [show k = 0 by omega,Nat.cast_zero,mul_zero] at hk
    exact absurd hk (by norm_num)
  refine ⟨h.degree,hb,hl,h.delta,h.tiny,?_⟩
  have he : (u:ℝ) < (1+5*((d:ℝ)+1)*p)*k/((d:ℝ)+1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hx := (lt_div_iff₀ (show 0 < (d:ℝ)+1 by positivity)).mp (sub_lt_iff_lt_add.mpr he)
  change ((d:ℝ)+1)*u ≤ k + δ*u
  linarith only [hx,mul_le_mul_of_nonneg_left hk (show 0 ≤ (d:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 6*((d:ℝ)+1)*p by positivity),
    mul_le_mul_of_nonneg_right h.reserve (Nat.cast_nonneg (α:=ℝ) u)]

end Papers.Paper01.KimLiu
