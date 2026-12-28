module

public import Papers.Paper01.KimLiu.ReductionRate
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

def hostMiss (d n : ℕ) := (n+1)/(d+1)

structure ClusterRoom (n d k c : ℕ) (δ p : ℝ) : Prop extends ReductionRate d δ p where
  many : 1 ≤ p*k
  large : 0 < c
  cover : (n:ℝ)+1 ≤ (1+p)*k*c

theorem ClusterRoom.charge (h : ClusterRoom n d k c δ p)
    {z : ℕ} {b : ℝ} (hb : b ≤ a*(2*p*k))
    (hc : ((z:ℝ)-b)*((1-p)*c) ≤ a*(hostMiss d n:ℝ)) :
    z ≤ a*clusterMiss d k p := by
  have hp := h.pos
  have hr : 0 < 1-p := by linarith only [h.small]
  have hl := h.large
  have hm : ((d:ℝ)+1)*hostMiss d n ≤ (n:ℝ)+1 := by
    exact_mod_cast (Nat.mul_div_le (n+1) (d+1))
  have hu : 1+p ≤ (1+3*p)*(1-p) := by
    linarith only [hp,mul_le_mul_of_nonneg_right h.small hp.le]
  have h₁ : ((d:ℝ)+1)*((z:ℝ)-b) ≤ a*((1+3*p)*k) := by
    apply le_of_mul_le_mul_right _ (show 0 < (1-p)*c by positivity)
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (d:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left (hm.trans h.cover) (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ (a:ℝ)*k*c by positivity)]
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)+1 by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left hb (show 0 ≤ (d:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left (clusterMiss_lower d k p) (Nat.cast_nonneg (α:=ℝ) a),
    show 0 ≤ (a:ℝ)*d*p*k by positivity]

theorem ClusterRoom.dense (h : ClusterRoom n d (Fintype.card I) c δ p)
    (s : Regular.System G U c ε η) (hη : η ≤ p)
    (hg : ∀ x B, miss G x B ≤ hostMiss d n) (i : I) (T : Finset I) :
    miss (reduced G U ε p) i T ≤ clusterMiss d (Fintype.card I) p := by
  have hh := s.reduced_miss (show p ≤ 1 by linarith only [h.small])
    (b := (hostMiss d n:ℝ)) (fun x B => Nat.cast_le.mpr (hg x B)) i T
  rw [sub_sub] at hh
  have hs := h.charge (a := 1) (b := 1+η*Fintype.card I)
    (z := miss (reduced G U ε p) i T)
    (by
      rw [Nat.cast_one]
      linarith only [h.many,mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]) (by simpa only [Nat.cast_one,one_mul] using hh)
  simpa only [one_mul] using hs

end Papers.Paper01.KimLiu
