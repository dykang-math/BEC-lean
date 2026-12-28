module

public import Papers.Paper01.Arrays.SwitchCost
import Mathlib.Tactic.Linarith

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

variable {U : Finset (P × X)}
variable {F : ↥H → Menu P X}

variable [Fintype X] [Fintype J]

theorem Batch.incompatible_cost (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (ht : 0 < t) (hC : 0 < C) (hz : max ζ ζ' ≤ 1)
    (h₂ : A2 L (enlarged A T) q) (a : P × X) :
    (∑ i, freq (options A F i) (fun u => (A.I a ∩ added i.val u).Nonempty)) ≤
      switchCost C t * max ζ ζ' := by
  rcases (A.I a).eq_empty_or_nonempty with h0|hn
  · have hx : 0 < max ζ ζ' := hg.1.trans_le (le_max_left _ _)
    have hw := switchCost_pos hC ht
    simp only [h0,Finset.empty_inter,freq,tally,selections]
    simp
    exact mul_nonneg hw.le hx.le
  exact h.test_cost hr hg ht hC hz h₂ (incompatible_mem hn)

/-- This includes the independent resampling cost at the same index.
It will only be used as an upper bound for the sum over other indices. -/
theorem Batch.conflict_cost (h : Batch A M F t ζ ζ')
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (ht : 0 < t) (hC : 0 < C) (hz : max ζ ζ' ≤ 1)
    (h₂ : A2 L (enlarged A T) q) (e : P × X) (u : Switch P X) (hu : Sound A e u) :
    (∑ i, freq (options A F i) (fun v => Conflict A e i.val u v)) ≤
      7 * (switchCost C t * max ζ ζ') := by
  let x := switchCost C t * max ζ ζ'
  have hx : 0 < x := mul_pos (switchCost_pos hC ht) (hg.1.trans_le (le_max_left _ _))
  let lose := fun (a : P × X) (_ : ↥H) (v : Switch P X) => a ∈ removed v
  let hit := fun (a : P × X) (i : ↥H) (v : Switch P X) => (A.I a ∩ added i.val v).Nonempty
  have hl := sum_freq_exists (options A F) (removed u) lose
    (fun a _ => h.remove_cost hr hg ht hC hz a)
  have ha := sum_freq_exists (options A F) (added e u) hit
    (fun a _ => h.incompatible_cost hr hg ht hC hz h₂ a)
  calc
    _ ≤ (∑ i, freq (options A F i) (fun v => ∃ a ∈ removed u, lose a i v)) +
        ∑ i, freq (options A F i) (fun v => ∃ a ∈ added e u, hit a i v) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (freq_or le_rfl le_rfl)
      apply freq_mono
      intro v _ hv
      rcases hv with ⟨a,hai⟩|hc
      · exact .inl ⟨a,Finset.mem_inter.mp hai⟩
      exact .inr hc
    _ ≤ ((removed u).card : ℝ) * x + ((added e u).card : ℝ) * x := add_le_add hl ha
    _ ≤ _ := by
      rw [hu.1]
      have hb : ((added e u).card : ℝ) ≤ 4 := by exact_mod_cast added_card e u
      change (↑(3:ℕ) : ℝ) * x + _ ≤ 7 * x
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hb hx.le]

end Papers.Paper01.Arrays
