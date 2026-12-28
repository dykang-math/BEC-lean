module

public import Papers.Paper01.Bijections.AvoidConflicts
public import Papers.Paper01.TableStatements
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.GraphCounts
open Table Parts Filter

/-- Complete the table at fixed parameters. The lower bound is used on
both widths. There is no upper bound on the larger width. -/
theorem completion_at {ε T : ℝ} {k : ℕ} (he : Room ε T)
    (hw : 64 ≤ ε*k) (hs : 8*16*allowance ε ≤ 1/4) : CompletionAt ε T k := by
  intro V W _ _ G _ F _ hG hF γ γ' a a' f g hγ hγ₁ hγ' hγ'₁ hf hg b d X Y φ O hi
  have hε : ε ≤ 1/32 := he.small.trans (by norm_num)
  have hr := hi.prepare hf hg (scale_of_pow he.pos hε hγ hγ₁) (scale_of_pow he.pos hε hγ' hγ'₁)
  exact hr.extend he (wide_of_le hG he.pos hw) (wide_of_le hF he.pos hw) hs

/-- Lemma 6.2. The threshold is chosen before the graphs, their frames
and the prescribed partial packing. -/
theorem lemma62 : Lemma62 := by
  obtain ⟨k₀,hk⟩ := eventually_atTop.1
    (eventually_room.and (eventually_allowance.and (eventually_ge_atTop 1)))
  refine ⟨k₀,(hk k₀ le_rfl).2.2,fun k h => ?_⟩
  exact completion_at (hk k h).1.1 (hk k h).1.2 (hk k h).2.1

end Papers.Paper01
