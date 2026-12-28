module

public import Papers.Paper01.KimLiu.EvenLast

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


variable (P : Profile G c d t m p a h z)
include P

/-- Tutte's alternative inside the last cell after a small loss. -/
theorem Profile.last_split (ht : t = 2) (hs : U ⊆ cell c none)
    (hb : 2*m ≤ U.card + 4*h) (he : Even U.card) (hn : ¬ Paired Gᶜ U) :
    ∃ X Y, Split Gᶜ U X Y (m-4*h) := by
  obtain ⟨_,_,_,_,_,_,hm,hz⟩ := P.room_sizes
  have hu := (Finset.card_le_card hs).trans P.last_upper
  rw [ht] at hu
  refine (pair_cut he (by omega) (fun x _ => ?_) (fun S hS hK => ?_)).resolve_left hn
  · have := P.missing x U
    omega
  exact (P.strong ht.ge).edge (hS.trans hs) (by omega)

omit [Fintype W] [Fintype I] P in
theorem miss_all (hn : ∀ y ∈ Y, ¬ G.Adj x y) : miss G x Y = Y.card := by
  rw [miss,Finset.filter_true_of_mem hn]

theorem Profile.miss_side (hd : Disjoint X Y) (hl : m-4*h+1 ≤ Y.card)
    (hn : ∀ y ∈ Y, ¬ G.Adj x y) : miss G x X ≤ 4*h := by
  have hh := (miss_add G x hd).le.trans (P.missing _ _)
  rw [miss_all hn] at hh
  omega

theorem Profile.pair_side (s : Split Gᶜ U X Y (m-4*h)) (hx : x ∈ X) :
    Paired Gᶜ (X.erase x) := by
  have he := Finset.card_erase_add_one hx
  obtain ⟨l,hl⟩ := s.oddA
  refine pairable ⟨l,by omega⟩ (fun y hy => ?_)
  have hle := (miss_mono G y (Finset.erase_subset x X)).trans
    (P.miss_side s.disjoint s.sizeB fun w hw =>
      ((G.compl_adj _ _).mp (s.cross _ (Finset.mem_of_mem_erase hy) _ hw)).2)
  have := s.sizeA
  have := P.room_sizes.2.2.2.2.2.2.1
  omega

/-- An edge from the deleted vertex to one odd side allows deletion of any
    vertex in the other side. -/
theorem Profile.move_deletion {v : W} (hv : v ∈ U)
    (s : Split Gᶜ (U.erase v) X Y (m-4*h))
    (hx : x ∈ X) (hvx : G.Adj v x) (hy : y ∈ Y) :
    Paired Gᶜ (U.erase y) := by
  have hv' (u : W) (hu : u ∈ X ∨ u ∈ Y) := Finset.mem_erase.mp (s.sides.mpr hu)
  have hxy := Finset.disjoint_left.mp s.disjoint hx
  have hx' := (hv' x (Or.inl hx)).2
  have hd : Disjoint (X.erase x) (Y.erase y) :=
    s.disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hs : Disjoint ({v,x} : Finset W) (X.erase x ∪ Y.erase y) := by
    refine Finset.disjoint_right.mpr ?_
    intro u hu hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hh.elim (hv' u (Or.inl (Finset.mem_of_mem_erase hu))).1 (Finset.mem_erase.mp hu).1
    · exact hh.elim (hv' u (Or.inr (Finset.mem_of_mem_erase hu))).1 fun h =>
        hxy (h ▸ Finset.mem_of_mem_erase hu)
  have he : ({v,x} : Finset W) ∪ (X.erase x ∪ Y.erase y) = U.erase y := by
    ext u
    by_cases e : u = v
    · subst u
      simp [hv,(hv' y (Or.inr hy)).1.symm]
    by_cases f : u = x
    · subst u
      have : x ≠ y := by rintro rfl; contradiction
      simp [hx',this]
    by_cases g : u = y
    · subst u
      simp [e,f,Finset.disjoint_right.mp s.disjoint hy]
    have iff' := s.sides (x := u)
    simp only [Finset.mem_erase,ne_eq,e,not_false_eq_true,true_and] at iff'
    simp [e,f,g,iff']
  rw [← he]
  exact (pair_edge hvx).join ((P.pair_side s hx).join (P.pair_side s.symm hy) hd) hs

end Papers.Paper01.KimLiu
