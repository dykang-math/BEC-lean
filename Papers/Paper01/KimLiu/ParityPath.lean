module

public import Papers.Paper01.KimLiu.OddLast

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


/-- A path reserved before any deletions. The middle may be exceptional. -/
structure Bridge {W I : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (a h : ℕ) (u v w : W) : Prop where
  center : c u = none
  left : c v = none
  right : c w = none
  good_left : v ∉ exceptional G c a
  good_right : w ∉ exceptional G c a
  diff : v ≠ w
  edge_left : G.Adj u v
  edge_right : G.Adj u w
  few : (commonIn G {v,w} (cell c none)).card ≤ h

omit [Fintype W] [Fintype I] in
theorem across_components (hm : 2*m ≤ B.card + 1) (hd : ∀ u, miss G u B ≤ m)
    (hx : x ∈ B) (hy : y ∈ B) (hn : x ≠ y) (he : ¬ G.Adj x y) :
    ∃ u ∈ B, G.Adj u x ∧ G.Adj u y := by
  let F (x : W) := insert x (B.filter (G.Adj x))
  have hs (x : W) (h : x ∈ B) : F x ⊆ B :=
    Finset.insert_subset h (Finset.filter_subset _ _)
  have hb (x : W) : B.card+1 ≤ (F x).card + m := by
    unfold F
    rw [Finset.card_insert_of_notMem (by simp)]
    have hh := hits_miss G x B
    unfold hitsIn at hh
    have := hd x
    omega
  have hi : 0 < (F x ∩ F y).card := by
    have := Finset.card_le_card (Finset.union_subset (hs x hx) (hs y hy))
    have := Finset.card_union_add_card_inter (F x) (F y)
    have := hb x
    have := hb y
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
  refine ⟨u,hs x hx h₁,?_⟩
  rcases Finset.mem_insert.mp h₁ with rfl | h₁
  · exact ((Finset.mem_insert.mp h₂).elim hn fun h => he (Finset.mem_filter.mp h).2.symm).elim
  have hau := (Finset.mem_filter.mp h₁).2
  rcases Finset.mem_insert.mp h₂ with rfl | h₂
  · exact (he hau).elim
  exact ⟨hau.symm,(Finset.mem_filter.mp h₂).2.symm⟩

variable (P : Profile G c d t m p a h z)
include P

theorem Profile.big_last (ht : t = 2) (ha : ∀ i, (cell c (some i)).card ≤ m) :
    2*m ≤ (cell c none).card + 1 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ] at hh
  have hsum := cell_sum c
  rw [Fintype.sum_option] at hsum
  have hh' := P.scale.order.1
  rw [← P.total,ht,add_mul] at hh'
  omega

/-- When neither parity reservation was possible, every eligible even
    remainder of good vertices can already be paired. -/
theorem Profile.no_bridge (ht : t = 2) (ha : ∀ i, (cell c (some i)).card ≤ m)
    (hn : ¬ ∃ u v w, Bridge G c a h u v w) (hs : U ⊆ cell c none)
    (hl : (cell c none \ U).card ≤ h)
    (hg : ∀ x ∈ U, x ∉ exceptional G c a) (he : Even U.card) : Paired Gᶜ U := by
  have hm := P.big_last ht ha
  have hu := Finset.card_sdiff_add_card_eq_card hs
  have := P.room_sizes.1
  by_contra hp
  obtain ⟨X,Y,s⟩ := P.last_split ht hs (by omega) he hp
  obtain ⟨v,hv⟩ := Finset.card_pos.mp ((Nat.succ_pos _).trans_le s.sizeA)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp ((Nat.succ_pos _).trans_le s.sizeB)
  have hvu := s.sides.mpr (Or.inl hv)
  have hwu := s.sides.mpr (Or.inr hw)
  obtain ⟨hne,hna⟩ := (G.compl_adj _ _).mp (s.cross _ hv _ hw)
  obtain ⟨u,hu,hv',hw'⟩ := across_components hm (fun x => P.missing x _) (hs hvu) (hs hwu) hne hna
  refine hn ⟨u,v,w,mem_cell.mp hu,mem_cell.mp (hs hvu),mem_cell.mp (hs hwu),
    hg v hvu,hg w hwu,hne,hv',hw',le_trans (Finset.card_le_card ?_) hl⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_commonIn.mp hy
  refine Finset.mem_sdiff.mpr ⟨h₁,fun h => ?_⟩
  rcases s.sides.mp h with h|h
  · exact ((G.compl_adj _ _).mp (s.cross _ h _ hw)).2 (h₂ w (by simp))
  exact ((G.compl_adj _ _).mp (s.cross _ hv _ h)).2 (h₂ v (by simp)).symm

end Papers.Paper01.KimLiu
