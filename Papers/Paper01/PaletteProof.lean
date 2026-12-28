module

public import Papers.Paper01.Coloring.MergeClasses
public import Papers.Paper01.Coloring.LargeColors
public import Papers.Paper01.PaletteStatements

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.Relabel

open Coloring Filter

/-- Lemma 6.4, uniform over all graphs, assignments and test families. -/
theorem lemma64 : Lemma64 := by
  intro α l s γ β h
  filter_upwards [h.vast,h.large_colors] with i hv hb
  intro V I _ _ G _ Γ _ n T B hp
  exact hp.reduce hv.toReady (hb V I G Γ n T B hp)
    (fun hc => hp.erase.small_colors hc hv)

end Papers.Paper01
