module

public import Papers.Shared.Combinatorics.GrowReserve

@[expose] public section

noncomputable section

namespace Papers.Shared.Reserve

open scoped Classical
variable {V I : Type*} {L : V → Finset I} {A B X Y : Finset V} {t : ℕ}

theorem Slack.hall (h : Slack L t X) (ho : Overlap L t) (hy : Y.card ≤ t)
    (ha : A ⊆ X ∪ Y) : A.card ≤ (A.biUnion L).card := by
  have hs : A \ (A ∩ X) ⊆ Y := by
    intro x hx
    obtain ⟨ha',hn⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (ha ha')).resolve_left (fun hh =>
      hn (Finset.mem_inter.mpr ⟨ha',hh⟩))
  have hc := Finset.card_sdiff_add_card_eq_card (show A ∩ X ⊆ A from Finset.inter_subset_left)
  have hl := (Finset.card_le_card hs).trans hy
  rcases (A ∩ X).eq_empty_or_nonempty with he|he
  · simp only [he,Finset.card_empty] at hc hl
    rcases A.eq_empty_or_nonempty with h₀|⟨x,hx⟩
    · simp [h₀]
    exact le_trans (by omega : A.card ≤ t)
      ((ho.single x).le.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem L hx)))
  have hh := (h _ Finset.inter_subset_right he).trans (Finset.card_le_card
    (Finset.biUnion_subset_biUnion_of_subset_left L (show A ∩ X ⊆ A from Finset.inter_subset_left)))
  omega

variable [Fintype I]

theorem Slack.complete (h : Slack L t X) (ho : Overlap L t) (hy : Y.card = t)
    (hx : X.card+t = Fintype.card I) (hd : Disjoint X Y) :
    ∃ e : ↥(X ∪ Y) ≃ I, ∀ x : ↥(X ∪ Y), e x ∈ L x.val := by
  let U := X ∪ Y
  let m : ↥U → Finset I := fun x => L x
  have hall (S : Finset ↥U) : S.card ≤ (S.biUnion m).card := by
    have hs : S.image Subtype.val ⊆ X ∪ Y := by
      intro x hm
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
      exact a.property
    have hh := h.hall ho hy.le hs
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.image_biUnion] at hh
    exact hh
  obtain ⟨g,hg,hg'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' m).mp hall
  have hc : Fintype.card ↥U = Fintype.card I := by
    rw [Fintype.card_coe,Finset.card_union_of_disjoint hd,hy,hx]
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩),hg'⟩

/-- The same X works for every admissible remainder Y. -/
theorem reserve (ht : t ≤ Fintype.card I) (ho : Overlap L t)
    (hs : ∀ X : Finset V, X.card+t < Fintype.card I → ∀ i : I, ∃ x ∉ X, i ∈ L x) :
    ∃ X : Finset V, X.card = Fintype.card I - t ∧
      ∀ Y : Finset V, Y.card = t → Disjoint X Y →
        ∃ e : ↥(X ∪ Y) ≃ I, ∀ x : ↥(X ∪ Y), e x ∈ L x.val := by
  obtain ⟨X,hx,h⟩ := exists_slack ho hs (Fintype.card I-t) (by omega)
  exact ⟨X,hx,fun _ hy hd => h.complete ho hy (by omega) hd⟩

end Papers.Shared.Reserve
