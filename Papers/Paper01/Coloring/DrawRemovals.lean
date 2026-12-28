module

public import Papers.Paper01.Coloring.DrawTrack
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Draws

variable {R Q e u w : ℝ} {m j k h : ℕ}

def removals (k : ℕ) (u : ℝ) := k + ⌈2*((k:ℝ)-u)⌉₊

theorem removal_bounds (hu : u ≤ k) (he : h = removals k u) :
    k ≤ h ∧ 2*((k:ℝ)-u) ≤ (h:ℝ)-k ∧ (h:ℝ)-k ≤ 2*((k:ℝ)-u)+1 := by
  subst h
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [removals,Nat.cast_add,add_sub_cancel_left]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith)).le⟩

theorem Track.remaining (ht : Track e k (j+1) m u) (hc : Constants Q e k)
    (hj : 2 ≤ j) (he : h = removals k u) :
    k ≤ h ∧ h < m ∧ (j+1:ℝ)*Q ≤ 2*(↑(m-h):ℝ) ∧ 3*(h:ℝ) ≤ 4*u := by
  obtain ⟨_,hu⟩ := ht.lower hc
  obtain ⟨hk,_,hh⟩ := removal_bounds ht.upper he
  have ha : 64*(h:ℝ) ≤ 67*Q := by linarith only [hc.hi,ht.gap,hc.small,hh]
  have hs := ht.size
  rw [Nat.cast_succ] at hs
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hm : (j+1:ℝ)*Q ≤ 2*((m:ℝ)-h) := by
    linarith only [hs,ha,mul_le_mul_of_nonneg_right hj' hc.pos.le,
      mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ j+1 by positivity),hc.pos]
  have hlt : (h:ℝ) < m := by
    linarith only [hm,mul_pos (show (0:ℝ) < j+1 by positivity) hc.pos]
  have hn := Nat.cast_lt.mp hlt
  rw [← Nat.cast_sub hn.le] at hm
  exact ⟨hk,hn,hm,by linarith only [hu,ha,hc.pos]⟩

theorem gap_growth (hj : (2:ℝ) ≤ j) (hu : u ≤ k)
    (he : (j:ℝ)*(u-w) = (h:ℝ)-u) (hh : (h:ℝ)-k ≤ 2*((k:ℝ)-u)+1) :
    ((k:ℝ)-w+1)*(j:ℝ)^3 ≤ ((k:ℝ)-u+1)*((j:ℝ)+1)^3 := by
  have hn : 0 ≤ (k:ℝ)-u+1 := by linarith
  have hc : (j:ℝ)*(u-w) ≤ 3*((k:ℝ)-u+1) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (j:ℝ)),
    mul_nonneg hn (show 0 ≤ 3*(j:ℝ)+1 by positivity)]

theorem Track.advance (ht : Track e k (j+1) m u) (hc : Constants Q e k)
    (hj : 2 ≤ j) (he : h = removals k u) (hw : (↑(m-h):ℝ) = j*w) :
    Track e k j (m-h) w ∧ k*u ≤ h*w := by
  obtain ⟨hk,hl,_,hm⟩ := ht.remaining hc hj he
  obtain ⟨_,hb,hh⟩ := removal_bounds ht.upper he
  have hs := ht.size
  have ht' := ht.cost
  rw [Nat.cast_succ] at hs ht'
  rw [Nat.cast_sub hl.le] at hw
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hE : (j:ℝ)*(u-w) = (h:ℝ)-u := by linarith
  have hku : u ≤ h := ht.upper.trans (Nat.cast_le.mpr hk)
  have hw' : w ≤ u := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < j by linarith)
    linarith
  have hd : 4*(u-w) ≤ 3*((h:ℝ)-k) := by
    linarith only [hE,hb,mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hw')]
  refine ⟨⟨hj,by rw [Nat.cast_sub hl.le]; exact hw,hw'.trans ht.upper,
    (gap_growth hj' ht.upper hE hh).trans ht'⟩,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg h),
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (Nat.cast_le.mpr hk))]

end Papers.Paper01.Coloring
