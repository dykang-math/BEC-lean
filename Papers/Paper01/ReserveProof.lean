module

public import Papers.Shared.Combinatorics.ReserveCandidates

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.Reserve
/-- Lemma 10.3. The reserve is chosen before the leftover set is known. -/
def Lemma103 : Prop :=
  ∀ (p t : ℕ), 0 < t → t < p → ∀ (V : Type) [Fintype V] (C : Fin p → Finset V),
    (∀ i, p ≤ (C i).card) →
    (∀ x y, t < (Finset.univ.filter fun i => x ∈ C i ∧ y ∈ C i).card) →
    ∃ X : Finset V, X.card = p-t ∧
      ∀ Y : Finset V, Y.card = t → Disjoint X Y →
        ∃ e : ↥(X ∪ Y) ≃ Fin p, ∀ x : ↥(X ∪ Y), x.val ∈ C (e x)

theorem lemma103 : Lemma103 := by
  intro p t _ ht V _ C hc hp
  simpa only [Fintype.card_fin] using of_candidates C
    (by simpa using ht.le : t ≤ Fintype.card (Fin p)) (by simpa using hc) hp

end Papers.Paper01
