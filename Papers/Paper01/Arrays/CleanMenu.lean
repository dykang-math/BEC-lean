module

public import Papers.Paper01.Arrays.ClashCount
import Mathlib.Tactic.Linarith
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

theorem Built.volume (h : Built D A M j e t ζ ζ') (ht : 0 < t)
    (hz : 0 < ζ) (hw : 0 < ζ') :
    t^3 * (ζ^3 * ζ'^3) * (size L j : ℝ)^3 ≤ (D.raw.card : ℝ) := by
  rw [Menu.raw_card,Nat.cast_mul,Nat.cast_mul]
  have hm := size_pos L j
  apply le_trans _ (mul_le_mul h.centers
    (mul_le_mul h.left h.right (by positivity) (Nat.cast_nonneg _))
    (by positivity) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

theorem Built.loss (h : Built D A M j e t ζ ζ') (hm : matching L M)
    (hv : M ⊆ entries L) (h₁ : A1 L T d o s q) (h₄ : A4 A q) (hq : 0 < q) :
    (D.raw.card : ℝ) ≤ ((D.clean A e).card : ℝ) + 9 * q^100 * (size L j : ℝ)^3 := by
  have hu : D.raw ⊆ D.clean A e ∪ selections D.raw (fun u =>
      (removed u).card ≠ 3 ∨ Clash A (added e u) (added e u)) := by
    intro u hu
    by_cases he : Sound A e u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,he⟩)
    exact Finset.mem_union_right _ (mem_selections.mpr ⟨hu,
      or_iff_not_imp_right.mpr (fun hn hr => he ⟨hr,hn⟩)⟩)
  have hb := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hu).trans
    (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hb
  apply hb.trans
  apply add_le_add le_rfl
  apply (tally_or (h.repeat_bound hm hv) (h.clash_bound hm hv h₄)).trans
  have ht := (inv_le_iff_one_le_mul₀ (pow_pos hq 100)).mp (h₁.1 j).1
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (size L j : ℝ))]

/-- No upper bound on the number of arrays enters the pruning step. -/
theorem clean_scale (hg : GraphParameters s ζ ζ' q)
    (hu : max ζ ζ' ≤ 1) (hs : 18 * max ζ ζ' ≤ t^3) :
    18 * q^100 ≤ t^3 * (ζ^3 * ζ'^3) := by
  have hz := hg.1
  have hw := hg.2.2.1
  have ha := lt_min hz hw
  have he := (min_le_left ζ ζ').trans (le_max_left ζ ζ')
  have hpow : q^100 ≤ (min ζ ζ')^7 := by
    rw [hg.2.2.2.2.1, ← pow_mul]
    exact pow_le_pow_of_le_one ha.le (he.trans hu) (by decide)
  calc
    _ ≤ 18 * (min ζ ζ')^7 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 18 * min ζ ζ' * ((min ζ ζ')^3 * (min ζ ζ')^3) := by ring
    _ ≤ _ := by
      have hp := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 18)).trans hs
      exact mul_le_mul hp
        (mul_le_mul (pow_le_pow_left₀ ha.le (min_le_left _ _) _)
          (pow_le_pow_left₀ ha.le (min_le_right _ _) _) (by positivity) (by positivity))
        (by positivity) ((show 0 ≤ 18 * min ζ ζ' by positivity).trans hp)

structure Stock (D : Menu P X) (A : Problem L) (e : P × X) : Prop where
  enough : (D.raw.card : ℝ) ≤ 2 * ((D.clean A e).card : ℝ)
  nonempty : (D.clean A e).Nonempty

theorem Built.stock (h : Built D A M j e t ζ ζ') (hm : matching L M)
    (hv : M ⊆ entries L) (hh : Hypotheses A T d o s ζ ζ' q)
    (ht : 0 < t) (hu : max ζ ζ' ≤ 1) (hs : 18 * max ζ ζ' ≤ t^3) :
    Stock D A e := by
  have hg := hh.parameters
  have hz := hg.1
  have hw := hg.2.2.1
  have hq : 0 < q := by rw [hg.2.2.2.2.1]; exact pow_pos (lt_min hz hw) _
  have hn := size_pos L j
  have hl := h.loss hm hv hh.a1 hh.a4 hq
  have hb := h.volume ht hz hw
  have hc := (mul_le_mul_of_nonneg_right (clean_scale hg hu hs)
    (pow_nonneg hn.le 3)).trans hb
  have he : (D.raw.card : ℝ) ≤ 2 * ((D.clean A e).card : ℝ) := by
    linarith only [hl,hc]
  refine ⟨he,Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ?_)⟩
  have hp : 0 < (D.raw.card : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < t^3 * (ζ^3 * ζ'^3) * (size L j : ℝ)^3) hb
  linarith only [hp,he]

theorem Stock.freq_le (h : Stock D A e) {p : Switch P X → Prop} {x : ℝ} (hx : 0 ≤ x)
    (hb : tally D.raw p ≤ x * D.raw.card) : freq (D.clean A e) p ≤ 2 * x := by
  rw [freq,div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty))]
  apply (tally_subset (Finset.filter_subset _ _) p).trans
  apply hb.trans
  exact (mul_le_mul_of_nonneg_left h.enough hx).trans_eq (by ring)

end Papers.Paper01.Arrays
