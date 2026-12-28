module

public import Papers.Paper01.Arrays.ChooseSwitches
public import Papers.Paper01.HitLemma

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats

open Arrays Blocks Shared.Hits

/-- Uniform transition from a retained matching to a complete constrained
placement. The menu fraction and all thresholds precede the instance. -/
theorem placementAt_of_retainAt {d o n : ℕ} {c₁ c C : ℝ}
    (hc₁ : 0 < c₁) (hc : 0 < c) (hC : 0 < C) (h : RetainAt d o n c₁ c C) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ PlacementAt d o s₀ := by
  obtain ⟨t,ht,n₁,hn₁,hscale⟩ := exists_switch_scale hc₁ hc hC
  obtain ⟨n₂,_,hlarge⟩ := large_threshold (switchCost C t) (d * 2 + (d + o + 2)) 1
  let n₃ := ⌈Real.exp (switchLog C t)⌉₊
  refine ⟨max (max n₁ n) (max n₂ n₃),hn₁.trans_le
    ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro s hs ζ ζ' q P X J _ _ _ L A T hh
  simp only [Nat.cast_max,max_le_iff] at hs
  have hlog : switchLog C t ≤ Real.log s :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _)
      ((Nat.le_ceil _).trans hs.2.2))).mpr ((Nat.le_ceil _).trans hs.2.2)
  obtain ⟨M,hr⟩ := h s hs.1.2 ζ ζ' q P X J L A T hh
  exact hr.place hh (hscale s hs.1.1 ζ ζ' q hh.parameters) hC hlog (hlarge s hs.2.1)

/-- The only remaining research hypothesis for the array lemma is retention. -/
theorem lemma42_of_lemma51 (h : Lemma51) : Lemma42 := by
  obtain ⟨c₁,hc₁,hr⟩ := h
  intro d o
  obtain ⟨c,C,hc,hC,n,_,hret⟩ := hr d o
  exact placementAt_of_retainAt hc₁ hc hC hret

end Papers.Paper01
