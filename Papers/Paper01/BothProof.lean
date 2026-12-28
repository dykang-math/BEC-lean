module

public import Papers.Paper01.Both.FinishBoard
public import Papers.Paper01.PaletteProof
public import Papers.Paper01.TableProof
public import Papers.Paper01.StructuralStatements

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.GraphCounts
open Both Table Scales Filter

/-- Proposition 3.2. The threshold is fixed before either graph.
The two sides are ordered by their numbers of units. -/
theorem proposition32 : Proposition32 := by
  obtain ⟨k₀,h₀,hc⟩ := lemma62
  have hp := lemma64 atTop (fun k : ℕ => (k:ℝ))
    (fun k => (structuralEpsilon k)^100/4) psi both_regime
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop k₀).and (eventually_window.and (eventually_room.and hp)))
  refine ⟨a,h₀.trans_le (ha a le_rfl).1,?_⟩
  intro n V W _ _ hn hm G F _ _ hs hd hu hr ht
  obtain ⟨hk,hw,⟨he,_⟩,hp'⟩ := ha (s G F) hs
  obtain ⟨f,g,h⟩ := choose_board G F hw hn hm hd hu hr ht
  exact h.pack (min_choice _ _) hp' he (hc _ hk)

end Papers.Paper01
