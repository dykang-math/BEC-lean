module

public import Papers.Paper01.Arrays.SwitchMarginals
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}

  {u v : Switch P X} {D : Menu P X}

variable {x : ℝ} {p : Switch P X → Prop}

theorem Stock.rate (h : Stock D A e) (hx : 0 < x) (hb : x * tally D.raw p ≤ D.raw.card) :
    freq (D.clean A e) p ≤ 2 / x := by
  rw [div_eq_mul_inv]
  apply h.freq_le (inv_nonneg.mpr hx.le)
  exact (le_inv_mul_iff₀ hx).mpr hb
theorem Stock.first_rate (h : Stock D A e) (ha : Pins D p Switch.first)
    (hx : 0 < x) (hr : x ≤ (D.l : ℝ)) : freq (D.clean A e) p ≤ 2 / x := by
  apply h.rate hx
  apply le_trans (mul_le_mul hr (ha.first) (Nat.cast_nonneg _)
    (show 0 ≤ (D.l : ℝ) by positivity))
  rw [Menu.raw_card,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Stock.last_rate (h : Stock D A e) (hb : Pins D p Switch.last)
    (hx : 0 < x) (hr : x ≤ (D.r : ℝ)) : freq (D.clean A e) p ≤ 2 / x := by
  apply h.rate hx
  apply le_trans (mul_le_mul hr (hb.last) (Nat.cast_nonneg _)
    (show 0 ≤ (D.r : ℝ) by positivity))
  rw [Menu.raw_card,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Stock.mid_rate (h : Stock D A e) (hf : Pins D p Switch.mid)
    (hx : 0 < x) (hr : x ≤ (D.middle.card : ℝ)) : freq (D.clean A e) p ≤ 2 / x := by
  apply h.rate hx
  apply le_trans (mul_le_mul hr (hf.mid) (Nat.cast_nonneg _)
    (show 0 ≤ (D.middle.card : ℝ) by positivity))
  rw [Menu.raw_card,Nat.cast_mul,Nat.cast_mul]

theorem Stock.left_rate (h : Stock D A e) (ha : Pins D p Switch.first) (hf : Pins D p Switch.mid)
    (hx : 0 < x) (hr : x ≤ (D.l : ℝ) * D.middle.card) : freq (D.clean A e) p ≤ 2 / x := by
  apply h.rate hx
  apply le_trans (mul_le_mul hr (ha.first_mid hf) (Nat.cast_nonneg _)
    (show 0 ≤ (D.l : ℝ) * D.middle.card by positivity))
  rw [Menu.raw_card,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Stock.right_rate (h : Stock D A e) (hb : Pins D p Switch.last) (hf : Pins D p Switch.mid)
    (hx : 0 < x) (hr : x ≤ (D.r : ℝ) * D.middle.card) : freq (D.clean A e) p ≤ 2 / x := by
  apply h.rate hx
  apply le_trans (mul_le_mul hr (hb.last_mid hf) (Nat.cast_nonneg _)
    (show 0 ≤ (D.r : ℝ) * D.middle.card by positivity))
  rw [Menu.raw_card,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Built.common_size (h : Built D A M j e t ζ ζ') (ht : 0 < t)
    (hz : 0 < ζ) (hw : 0 < ζ') :
    t * (min ζ ζ')^2 * size L j ≤ D.l ∧
    t * (min ζ ζ')^2 * size L j ≤ D.middle.card ∧
    t * (min ζ ζ')^2 * size L j ≤ D.r := by
  have ha := (lt_min hz hw).le
  refine ⟨le_trans ?_ h.left,le_trans ?_ h.centers,le_trans ?_ h.right⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha (min_le_left _ _) _) ht.le) (Nat.cast_nonneg _)
  · rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le) (min_le_right _ _)
      ha (mul_nonneg ht.le hz.le)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha (min_le_right _ _) _) ht.le) (Nat.cast_nonneg _)

theorem Built.removal_rate (h : Built D A M j e t ζ ζ') (hs : Stock D A e)
    (ht : 0 < t) (hz : 0 < ζ) (hw : 0 < ζ') (a : P × X) :
    freq (D.clean A e) (fun u => a ∈ removed u) ≤
      6 / (t * (min ζ ζ')^2 * size L j) := by
  obtain ⟨hl,hc,hr⟩ := h.common_size ht hz hw
  have hx := mul_pos (mul_pos ht (pow_pos (lt_min hz hw) 2)) (size_pos L j)
  have h₁ : Pins D (fun u => a = u.first) Switch.first := fun _ _ hi _ _ hk => hi.symm.trans hk
  have h₂ : Pins D (fun u => a = u.mid) Switch.mid := fun _ _ hi _ _ hk => hi.symm.trans hk
  have h₃ : Pins D (fun u => a = u.last) Switch.last := fun _ _ hi _ _ hk => hi.symm.trans hk
  have hh := freq_or (hs.first_rate h₁ hx hl) (freq_or (hs.mid_rate h₂ hx hc)
    (hs.last_rate h₃ hx hr))
  apply le_trans _ (hh.trans_eq (by ring))
  apply freq_mono
  simp only [removed,Finset.mem_insert,Finset.mem_singleton,imp_self,implies_true]

end Papers.Paper01.Arrays
