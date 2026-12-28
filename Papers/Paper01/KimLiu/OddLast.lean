module

public import Papers.Paper01.KimLiu.LastSplit

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Papers.Shared.DenseMatching

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

variable {X Y : Finset W}


def removable {W : Type} (G : SimpleGraph W) (U : Finset W) :=
  U.filter fun x => Paired Gᶜ (U.erase x)

omit [DecidableRel G.Adj] [Fintype W] in
theorem mem_removable : x ∈ removable G U ↔ x ∈ U ∧ Paired Gᶜ (U.erase x) := Finset.mem_filter

variable (P : Profile G c d t m p a h z)
include P

theorem Profile.odd_sides (ht : t = 2) (hs : U ⊆ cell c none)
    (hb : 2*m+1 ≤ U.card + 4*h) (he : Odd U.card)
    (hx : x ∈ U) (hn : x ∉ removable G U) :
    ∃ X Y, Split Gᶜ (U.erase x) X Y (m-4*h) ∧ Y ⊆ removable G U := by
  have her := Finset.card_erase_add_one hx
  obtain ⟨l,hl⟩ := he
  obtain ⟨X,Y,s⟩ := P.last_split ht ((Finset.erase_subset x U).trans hs) (by omega)
    ⟨l,by omega⟩ (fun hp => hn (mem_removable.mpr ⟨hx,hp⟩))
  have hpos : 0 < hitsIn G x (U.erase x) := by
    have := P.room_sizes.2.2.2.2.2.2.1
    have := P.room_sizes.1
    have := P.missing x (U.erase x)
    have := hits_miss G x (U.erase x)
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hy
  rcases s.sides.mp hy with hy|hy
  · exact ⟨X,Y,s,fun _ hw => mem_removable.mpr
      ⟨Finset.mem_of_mem_erase (s.sides.mpr (Or.inr hw)),P.move_deletion hx s hy ha hw⟩⟩
  exact ⟨Y,X,s.symm,fun _ hw => mem_removable.mpr
    ⟨Finset.mem_of_mem_erase (s.sides.mpr (Or.inl hw)),P.move_deletion hx s.symm hy ha hw⟩⟩

theorem Profile.many_removable (ht : t = 2) (hs : U ⊆ cell c none)
    (hb : 2*m+1 ≤ U.card + 4*h) (he : Odd U.card) :
    m - 4*h + 1 ≤ (removable G U).card := by
  by_cases hsub : U ⊆ removable G U
  · have := P.room_sizes.2.2.2.2.2.2.1
    exact le_trans (by omega) (Finset.card_le_card hsub)
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp hsub
  obtain ⟨_,_,s,h⟩ := P.odd_sides ht hs hb he hx hn
  exact s.sizeB.trans (Finset.card_le_card h)

/-- Two vertices with few common neighbors cannot both be irremovable. -/
theorem Profile.one_removable (ht : t = 2) (hs : U ⊆ cell c none)
    (hb : 2*m+1 ≤ U.card + 4*h) (he : Odd U.card)
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hc : (commonIn G {x,y} (cell c none)).card ≤ h) :
    x ∈ removable G U ∨ y ∈ removable G U := by
  by_contra! hn
  obtain ⟨X,Y,s,hsub⟩ := P.odd_sides ht hs hb he hx hn.1
  have hY := (s.sides.mp (Finset.mem_erase.mpr ⟨hne.symm,hy⟩)).resolve_right
    (fun h => hn.2 (hsub h))
  have h₁ := P.miss_side s.disjoint s.sizeB (x := x) fun w hw h =>
    hn.2 (mem_removable.mpr ⟨hy,P.move_deletion hx s.symm hw h hY⟩)
  have h₂ := P.miss_side s.disjoint s.sizeB (x := y) fun w hw =>
    ((G.compl_adj _ _).mp (s.cross y hY w hw)).2
  have h₃ := common_lower_uniform G (U := {x,y}) (S := X) (m := 4*h)
    (by simp [h₁,h₂])
  rw [Finset.card_pair hne] at h₃
  have h₄ : X ⊆ cell c none :=
    fun _ hu => hs (Finset.mem_of_mem_erase (s.sides.mpr (Or.inl hu)))
  have hh : (commonIn G {x,y} X).card ≤ h :=
    le_trans (Finset.card_le_card fun _ hu =>
      mem_commonIn.mpr ⟨h₄ (mem_commonIn.mp hu).1,(mem_commonIn.mp hu).2⟩) hc
  have := s.sizeA
  have := P.room_sizes.2.2.2.2.2.2.1
  omega

theorem Profile.primary_removable (ht : t = 2) (hs : U ⊆ cell c none)
    (hb : 2*m+1 ≤ U.card + 4*h) (he : Odd U.card)
    (hp : ∀ x ∈ S, c x ≠ none) (hc : S.card = 2) :
    ∃ v ∈ removable G U, ∀ x ∈ S, G.Adj v x := by
  have h₁ : removable G U ⊆ cell c none := fun _ hv => hs (mem_removable.mp hv).1
  have h₂ := common_lower_uniform G (U := S) (S := removable G U) (m := 5*h)
    fun x hx => (miss_mono G x h₁).trans (P.primary_miss (hp x hx))
  rw [hc] at h₂
  have := P.many_removable ht hs hb he
  have := P.room_sizes.2.2.2.2.2.2.1
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (commonIn G S (removable G U)).card by omega)
  exact ⟨v,mem_commonIn.mp hv⟩

end Papers.Paper01.KimLiu
