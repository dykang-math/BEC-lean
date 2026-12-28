module

public import Papers.Shared.Probability.BijectionLocalLemma

@[expose] public section

namespace Papers.Paper01

open Papers.Shared Papers.Shared.Listed
open scoped Classical

universe u v w z

/-- Lemma 4.4. Lists of assignments are written in reverse chronological order. -/
def Lemma44 : Prop :=
  ∀ (J : Type u) [Fintype J] (P : J → Type v) (V : J → Type w)
    [∀ a, Fintype (P a)] [∀ a, Fintype (V a)] (L : ∀ a, P a → Finset (V a)),
    (∀ a, Fintype.card (P a) = Fintype.card (V a)) →
    (∀ a x, (restricted (L a)).card < (L a x).card) →
    ∀ (ι : Type z) [Fintype ι] (F : ι → List (Assignment P V)),
    (∀ i, Valid L (F i)) → (∀ i, Positive L (F i)) →
    Nonempty (Sample L) ∧
    @LopsidedCondition _ _ ⊤ (law (Sample L)) (event L ∘ F) (graph F) (weight L ∘ F) ∧
    (Full L → ∀ i, weight L (F i) = (law (Sample L)).real (event L (F i)))

theorem lemma44 : Lemma44.{u,v,w,z} := by
  intro J _ P V _ _ L hc hr ι _ F hv hp
  have hn := sample_nonempty L hc hr
  exact ⟨hn, conditional_bound hv hp, fun h i => (event_prob_full h (hv i) (hp i)).symm⟩

end Papers.Paper01
