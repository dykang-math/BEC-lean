module

public import Papers.Paper01.Coloring.SeatScale
public import Papers.Paper01.Coloring.ColorSeats
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {s γ β q L K m U t : ℝ}

theorem Boost.factor (h : Boost s γ β q L) :
    (1+q/20)^2 ≤ 1+q/4 := by
  have h1 : q ≤ 1 := by linarith [h.le,h.small]
  nlinarith only [h1,h.pos]

theorem Boost.triangle (h : Boost s γ β q L) (he : K*m = U) :
    (1-γ)*K^2*((1+q/20)*m)^2 ≤ (1-γ/8)*U^2 := by
  rw [← he,mul_pow,mul_pow]
  have ht : (1-γ)*(1+q/20)^2 ≤ 1-γ/8 := by
    apply (mul_le_mul_of_nonneg_left h.factor (sub_nonneg.mpr h.small)).trans
    linarith only [h.le,h.pos,mul_nonneg (show 0 ≤ γ by linarith [h.le,h.pos]) h.pos.le]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ K^2*m^2 by positivity)]

theorem Boost.polynomial (h : Boost s γ β q L) (hm : 0 ≤ m) (ht : m ≤ 2*s) :
    (1+q/20)*m ≤ 3*s := by
  have ht' : q ≤ 1 := by linarith [h.le,h.small]
  linarith only [mul_le_mul_of_nonneg_right ht' hm,ht,hm]

theorem Boost.fit (h : Boost s γ β q L) (hb : 0 < β) (hm : L ≤ m) (hp : 0 < m)
    (hn : 1 ≤ t) (ht : (1-β)*(t-1) ≤ m) :
    t ≤ (1+q/20)*m := by
  have he : 64 ≤ q*m := h.room.trans (mul_le_mul_of_nonneg_left hm h.pos.le)
  have hb' : β ≤ 1/2 := by linarith [h.beta,h.le,h.small]
  have hc : 1 ≤ (1+2*β)*(1-β) := by nlinarith
  have ha : t-1 ≤ (1+2*β)*m := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+2*β))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sub_nonneg.mpr hn) hc
  linarith only [ha,he,mul_le_mul_of_nonneg_right h.beta hp.le]

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}

theorem Problem.max_ge_mean (h : Problem s γ β G Γ n T B) (hk : (0:ℝ) < Fintype.card I)
    (he : Fintype.card I*m = (Fintype.card V:ℝ)) :
    m ≤ (topSize n:ℝ) := by
  apply le_of_mul_le_mul_left _ hk
  rw [he,← h.total,← Nat.cast_mul]
  apply Nat.cast_le.mpr
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => size_le_top n i)

theorem Problem.top_fit (h : Problem s γ β G Γ n T B) (hk : (0:ℝ) < Fintype.card I)
    (he : Fintype.card I*m = (Fintype.card V:ℝ)) (hp : 0 < m)
    (hs : Ready s L β) (hb : Boost s γ β q L) (hm : L ≤ m) :
    (topSize n:ℝ) ≤ (1+q/20)*m := by
  have ht := hs.one.trans (hm.trans (h.max_ge_mean hk he))
  apply hb.fit hs.betaPos hm hp ht
  have hh := h.few.lower (Nat.one_le_cast.mp ht)
  rw [h.total,← he,mul_right_comm,mul_comm _ (Fintype.card I:ℝ)] at hh
  exact le_of_mul_le_mul_left hh hk

end Papers.Paper01.Coloring
