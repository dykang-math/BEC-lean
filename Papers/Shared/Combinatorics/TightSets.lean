module

public import Papers.Shared.Combinatorics.ListedBijection
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace Papers.Shared.Reserve

open scoped Classical
variable {V I : Type*} {L : V → Finset I} {A B X Y : Finset V} {t : ℕ}

def Overlap (L : V → Finset I) (t : ℕ) := ∀ x y, t < (L x ∩ L y).card

def Slack (L : V → Finset I) (t : ℕ) (X : Finset V) :=
  ∀ A ⊆ X, A.Nonempty → A.card+t ≤ (A.biUnion L).card

def Tight (L : V → Finset I) (t : ℕ) (A : Finset V) :=
  A.Nonempty ∧ (A.biUnion L).card = A.card+t

theorem Overlap.single (h : Overlap L t) (x : V) : t < (L x).card := by
  simpa using h x x

theorem Slack.inter (h : Slack L t X) (ho : Overlap L t)
    (ha : A ⊆ X) (na : A.Nonempty) (nb : B.Nonempty) :
    (A ∩ B).card + t ≤ (A.biUnion L ∩ B.biUnion L).card := by
  rcases (A ∩ B).eq_empty_or_nonempty with hs|hs
  · rw [hs,Finset.card_empty,Nat.zero_add]
    obtain ⟨x,hx⟩ := na
    obtain ⟨y,hy⟩ := nb
    exact (ho x y).le.trans (Finset.card_le_card (Finset.inter_subset_inter
      (Finset.subset_biUnion_of_mem L hx) (Finset.subset_biUnion_of_mem L hy)))
  apply (h _ (Finset.inter_subset_left.trans ha) hs).trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨x,hx,hj⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨hh,hk⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hh,hj⟩,
    Finset.mem_biUnion.mpr ⟨x,hk,hj⟩⟩

theorem Slack.union (h : Slack L t X) (ho : Overlap L t)
    (ha : A ⊆ X) (hb : B ⊆ X) (ta : Tight L t A) (tb : Tight L t B) :
    Tight L t (A ∪ B) := by
  have hn : (A ∪ B).Nonempty := ta.1.mono Finset.subset_union_left
  refine ⟨hn,Nat.le_antisymm ?_ (h _ (Finset.union_subset ha hb) hn)⟩
  have ht := h.inter ho ha ta.1 tb.1
  have hi := Finset.card_union_add_card_inter (A.biUnion L) (B.biUnion L)
  have hu := Finset.card_union_add_card_inter A B
  rw [Finset.union_biUnion]
  rw [ta.2,tb.2] at hi
  omega

/-- A largest tight subset contains every other tight subset. -/
theorem Slack.largest (h : Slack L t X) (ho : Overlap L t) :
    ∃ B ⊆ X, (B = ∅ ∨ Tight L t B) ∧ ∀ A ⊆ X, Tight L t A → A ⊆ B := by
  let T := X.powerset.filter (fun A => A = ∅ ∨ Tight L t A)
  have ht : ∅ ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),Or.inl rfl⟩
  obtain ⟨B,hb,hm⟩ := Finset.exists_max_image T Finset.card ⟨∅,ht⟩
  obtain ⟨hs,hh⟩ := Finset.mem_filter.mp hb
  have hs' := Finset.mem_powerset.mp hs
  refine ⟨B,hs',hh,?_⟩
  intro A ha ta
  have hu : Tight L t (A ∪ B) := by
    rcases hh with rfl|tb
    · simpa
    exact h.union ho ha hs' ta tb
  have hc := hm _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.union_subset ha hs'),Or.inr hu⟩)
  exact Finset.subset_union_left.trans (Finset.eq_of_subset_of_card_le
    Finset.subset_union_right hc).symm.subset

end Papers.Shared.Reserve
