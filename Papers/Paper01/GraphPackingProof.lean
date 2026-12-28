module

public import Papers.Paper01.Blocks.ArrayHypotheses
public import Papers.Paper01.RetainProof

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Arrays

/-- Choose both polynomial exponents before any graph, test or numerical data. -/
theorem lemma41 : Lemma41 := by
  intro d o
  obtain ⟨n₁,hn₁,hblocks⟩ := choose_blocks d o
  obtain ⟨n₂,_,hplace⟩ := lemma42 3 (o+3)
  refine ⟨max n₁ n₂,hn₁.trans_le (le_max_left ..),?_⟩
  intro s hs ζ ζ' q hg n _ X V _ _ hx hv G F _ _ R T E B B' hf h₁ h₂ h₃ h₄
  rw [Nat.cast_max,max_le_iff] at hs
  obtain ⟨he,hc⟩ := hblocks s hs.1
  obtain ⟨D,σ,π,hw⟩ := hc ζ ζ' q hg n X V hx hv G F B B' R T E h₁ h₃ h₄
  have h : Ready D σ π G F R T E d o s ζ ζ' B B' :=
    ⟨hw,he,hg,by rwa [Fintype.card_fin],by rwa [Fintype.card_fin],
      by rwa [Fintype.card_fin],h₃,h₄⟩
  exact packing_of_placement (hplace s hs.2 ζ ζ' q _ _ _ _ _ _ h.arrays)

end Papers.Paper01
