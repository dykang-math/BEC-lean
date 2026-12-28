module

public import Papers.Paper01.Arrays.Restore
public import Papers.Paper01.PlacementReduction

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Rounds

/-- Retention with an absolute rectangle coefficient, uniformly over all families. -/
theorem lemma51 : Lemma51 := by
  refine ⟨θ^2/16, by norm_num [θ], ?_⟩
  intro d o
  obtain ⟨n,hn,hl⟩ := round_scale_threshold d (d+o+2)
  refine ⟨θ^2/32,50,by norm_num [θ],by norm_num,max n ⌈Real.exp 16⌉₊,
    hn.trans_le (le_max_left ..),?_⟩
  intro s hs ζ ζ' q P X J _ _ _ L A T hh
  rw [Nat.cast_max,max_le_iff] at hs
  have he := (Nat.le_ceil (Real.exp 16)).trans hs.2
  have hc := hl s hs.1 ζ ζ' q hh.parameters
  obtain ⟨τ,ht⟩ := duration_exists hc.positive (hc.half.trans_lt (by norm_num))
  have hf {a : ℝ} (ha : a ≤ 16) : Real.exp a ≤ s := (Real.exp_le_exp.mpr ha).trans he
  have g : Setting A (enlarged A T) d (d+o+2) s ζ ζ' q τ :=
    ⟨hh.enlarge (hf (by norm_num)),hc,ht.schedule hh.parameters (hf (by norm_num)),
      fun S hS => ((mem_enlarged A T S).mp hS).1,
      fun _ _ hI => incompatible_mem hI⟩
  obtain ⟨M,w,h⟩ := g.run τ 0 le_rfl
  exact ⟨M,h.retained g (retain_scale hh.parameters
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he))⟩

/-- Complete the same retained matching by the simultaneous safe switches. -/
theorem lemma42 : Lemma42 :=
  lemma42_of_lemma51 lemma51

end Papers.Paper01
