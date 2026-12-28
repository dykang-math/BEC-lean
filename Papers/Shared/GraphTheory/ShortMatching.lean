module

public import Papers.Shared.GraphTheory.OrientedMatching
public import Papers.Shared.GraphTheory.Nonneighbors

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical

open Papers.Shared

variable {W : Type*} {G : SimpleGraph W} {A : Finset W} {M : Finset (W × W)}
  {x y u v : W} {k : ℕ}

theorem Pairs.erase_free (h : Pairs G A M) {i : W × W} (hi : i ∈ M) :
    Disjoint (ends i) (used (M.erase i)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hx'
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact Finset.disjoint_left.mp (h.unique hi hj hne.symm) hx he

theorem Pairs.augment (h : Pairs G A M) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (h₁ : x ∉ used M) (h₂ : y ∉ used M) (hi : (u,v) ∈ M) (e₁ : G.Adj x u)
    (e₂ : G.Adj y v) : ∃ L, Pairs G A L ∧ L.card = M.card + 1 := by
  let R := M.erase (u,v)
  have hs : R ⊆ M := Finset.erase_subset _ _
  have hu : u ∉ used R := Finset.disjoint_left.mp (h.erase_free hi) (by simp [ends])
  have hv : v ∉ used R := Finset.disjoint_left.mp (h.erase_free hi) (by simp [ends])
  have hsub : used R ⊆ used M := Finset.biUnion_subset_biUnion_of_subset_left _ hs
  have hi' := h.inside _ hi
  have hh := (h.subset hs).insert hx hi'.1 e₁ (fun he => h₁ (hsub he)) hu
  have hyn : y ≠ u := fun he => h₂ (mem_used.mpr ⟨_,hi,Or.inl he⟩)
  have hvn : v ≠ x := fun he => h₁ (mem_used.mpr ⟨_,hi,Or.inr he.symm⟩)
  have hvu : v ≠ u := (h.edge _ hi).ne.symm
  have hj : y ∉ used (Insert.insert (x,u) R) := by
    rw [used,Finset.biUnion_insert]
    exact fun he => (Finset.mem_union.mp he).elim
      (by simp [ends,hne.symm,hyn]) (fun he => h₂ (hsub he))
  have hk : v ∉ used (Insert.insert (x,u) R) := by
    rw [used,Finset.biUnion_insert]
    exact fun he => (Finset.mem_union.mp he).elim (by simp [ends,hvn,hvu]) hv
  refine ⟨_,hh.insert hy hi'.2 e₂ hj hk,?_⟩
  rw [Finset.card_insert_of_notMem (fun he => hj (mem_used.mpr ⟨_,he,Or.inl rfl⟩)),
    Finset.card_insert_of_notMem (fun he => hu (mem_used.mpr ⟨_,he,Or.inr rfl⟩)),
    Finset.card_erase_of_mem hi]
  have := Finset.card_pos.mpr ⟨_,hi⟩
  omega

variable [DecidableRel G.Adj]

theorem Pairs.degree_sum (h : Pairs G A M) (hc : Covers G A M)
    (hx : x ∈ A) (h₁ : x ∉ used M) :
    hitsIn G x A = ∑ i ∈ M, hitsIn G x (ends i) := by
  have he : A.filter (G.Adj x) = (used M).filter (G.Adj x) := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun a => ⟨(hc x hx y a.1 a.2).resolve_left h₁,a.2⟩,fun a => ⟨h.used_sub a.1,a.2⟩⟩
  unfold hitsIn
  rw [he]
  simp only [Finset.card_filter]
  exact Finset.sum_biUnion h.unique

theorem Pairs.short_or_large (h : Pairs G A M)
    (hmax : ∀ L, Pairs G A L → L.card ≤ M.card)
    (hs : 2*k ≤ A.card) (hd : ∀ x ∈ A, k ≤ hitsIn G x A) : k ≤ M.card := by
  by_contra! hlt
  have hc : Covers G A M := by
    intro x hx y hy he
    by_contra! hno
    have hh := hmax _ (h.insert hx hy he hno.1 hno.2)
    rw [Finset.card_insert_of_notMem (fun hh => hno.1 (mem_used.mpr ⟨_,hh,Or.inl rfl⟩))] at hh
    omega
  have hleft : 1 < (A \ used M).card := by
    have := Finset.card_sdiff_add_card_eq_card h.used_sub
    rw [h.used_card] at this
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hleft
  obtain ⟨hx,h₁⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,h₂⟩ := Finset.mem_sdiff.mp hy
  have hcost (i : W × W) (hi : i ∈ M) :
      hitsIn G x (ends i) + hitsIn G y (ends i) ≤ 2 := by
    obtain ⟨u,v⟩ := i
    have h₃ (a : G.Adj x u) (b : G.Adj y v) : False := by
      obtain ⟨L,hL,he⟩ := h.augment hx hy hne h₁ h₂ hi a b
      have := hmax _ hL
      omega
    have h₄ (a : G.Adj y u) (b : G.Adj x v) : False := by
      obtain ⟨L,hL,he⟩ := h.augment hy hx hne.symm h₂ h₁ hi a b
      have := hmax _ hL
      omega
    have hu : u ≠ v := (h.edge _ hi).ne
    simp only [hitsIn,ends,Finset.card_filter,Finset.sum_pair hu]
    split_ifs <;> first | omega | exact (h₃ (by assumption) (by assumption)).elim |
      exact (h₄ (by assumption) (by assumption)).elim
  have he := Finset.sum_le_sum hcost
  rw [Finset.sum_add_distrib,← h.degree_sum hc hx h₁,← h.degree_sum hc hy h₂,
    Finset.sum_const,smul_eq_mul] at he
  have := hd x hx
  have := hd y hy
  omega

theorem short_matching [Fintype W] (hs : 2*k ≤ A.card) (hd : ∀ x ∈ A, k ≤ hitsIn G x A) :
    ∃ M, Pairs G A M ∧ M.card = k := by
  obtain ⟨M,hM⟩ : ∃ M, Pairs G A M := ⟨∅,by constructor <;> simp⟩
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (Pairs G A)) Finset.card
    ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hM⟩⟩
  have h := (Finset.mem_filter.mp hL).2
  obtain ⟨S,hs',he⟩ := Finset.exists_subset_card_eq (h.short_or_large
    (fun T ht => hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ T,ht⟩)) hs hd)
  exact ⟨_,h.subset hs',he⟩

end Papers.Shared.GraphCounts
