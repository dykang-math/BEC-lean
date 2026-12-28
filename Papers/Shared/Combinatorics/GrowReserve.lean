module

public import Papers.Shared.Combinatorics.TightSets

@[expose] public section

noncomputable section

namespace Papers.Shared.Reserve

open scoped Classical
variable {V I : Type*} {L : V → Finset I} {A B X Y : Finset V} {t : ℕ}

theorem Slack.grow (h : Slack L t X) (ho : Overlap L t) {i : I} {x : V}
    (hi : i ∈ L x) (hf : ∀ A ⊆ X, Tight L t A → i ∉ A.biUnion L) :
    Slack L t (insert x X) := by
  intro A ha hn
  by_cases hx : x ∈ A
  · let B := A.erase x
    have hb : B ⊆ X := (Finset.erase_subset_erase x ha).trans (Finset.erase_insert_subset ..)
    have hc : B.card+1 = A.card := Finset.card_erase_add_one hx
    have ht : B.biUnion L ⊆ A.biUnion L := Finset.biUnion_subset_biUnion_of_subset_left L
      (Finset.erase_subset ..)
    rcases B.eq_empty_or_nonempty with he|he
    · have hl := (ho.single x).trans_le (Finset.card_le_card (Finset.subset_biUnion_of_mem L hx))
      rw [he,Finset.card_empty] at hc
      omega
    have hl := h _ hb he
    rcases hl.eq_or_lt with heq|hs
    · have hs : B.biUnion L ⊂ A.biUnion L := (Finset.ssubset_iff_of_subset ht).mpr
        ⟨i,Finset.mem_biUnion.mpr ⟨x,hx,hi⟩,hf B hb ⟨he,heq.symm⟩⟩
      have hh := Finset.card_lt_card hs
      omega
    have hh := Finset.card_le_card ht
    omega
  exact h A (fun a hm => (Finset.mem_insert.mp (ha hm)).resolve_left
    (fun he => hx (he ▸ hm))) hn

variable [Fintype I]

theorem Slack.fresh (h : Slack L t X) (ho : Overlap L t)
    (hn : X.card+t < Fintype.card I) :
    ∃ i : I, ∀ A ⊆ X, Tight L t A → i ∉ A.biUnion L := by
  obtain ⟨B,hb,ht,hb'⟩ := h.largest ho
  have hc : (B.biUnion L).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    rcases ht with rfl|ht
    · simpa using (show 0 < Fintype.card I by omega)
    rw [ht.2]
    exact (Nat.add_le_add_right (Finset.card_le_card hb) _).trans_lt hn
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨i,?_⟩
  intro A ha ht'
  exact fun hm => hi (Finset.biUnion_subset_biUnion_of_subset_left L (hb' _ ha ht') hm)

theorem exists_slack (ho : Overlap L t)
    (hs : ∀ X : Finset V, X.card+t < Fintype.card I → ∀ i : I, ∃ x ∉ X, i ∈ L x)
    (k : ℕ) (hk : k+t ≤ Fintype.card I) : ∃ X : Finset V, X.card = k ∧ Slack L t X := by
  induction k with
  | zero =>
    refine ⟨∅,rfl,?_⟩
    rintro A ha ⟨x,hx⟩
    exact (Finset.notMem_empty x (ha hx)).elim
  | succ k ih =>
    obtain ⟨X,hx,h⟩ := ih (by omega)
    have hn : X.card+t < Fintype.card I := by omega
    obtain ⟨i,hi⟩ := h.fresh ho hn
    obtain ⟨x,hf,hm⟩ := hs X hn i
    exact ⟨insert x X,by rw [Finset.card_insert_of_notMem hf,hx],h.grow ho hm hi⟩

end Papers.Shared.Reserve
