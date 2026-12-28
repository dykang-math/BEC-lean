module

public import Papers.Paper01.Coloring.PaletteProblem

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.Relabel

open Coloring Filter

def PaletteAt (s γ β : ℝ) : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (n : I → ℕ) (T : Finset (Finset V))
    (B : V → I → Prop), Problem s γ β G Γ n T B → Solvable s G Γ n T B

/-- Lemma 6.4 for every admissible family of parameters. The threshold
precedes all graphs, requested sizes, tests and prohibitions. -/
def Lemma64 : Prop :=
  ∀ {α : Type} (l : Filter α) (s γ β : α → ℝ), Regime l s γ β →
    ∀ᶠ i in l, PaletteAt (s i) (γ i) (β i)

end Papers.Paper01
