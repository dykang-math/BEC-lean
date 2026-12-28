module

public import Papers.Paper01.KimLiu.RemainingCounts

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Papers.Shared.DenseMatching



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

  (b : Booking G c t a src E) (V : Prepared G c d t a h src dst E K D R U k)

include P

theorem Profile.close_first (ht : t = 2) (hi : i ≠ none)
    (se : Seed G c a i 2 S) (he : c x = none) (hg : x ∉ exceptional G c a)
    (hn : ∀ y ∈ S, G.Adj x y) (ha : A.card ≤ h) :
    ∃ T, G.IsNClique (d+1) T ∧ T ∩ cell c none = {x} ∧ load c T = row t i none ∧
      (∀ v ∈ T, v = x ∨ v ∈ S ∨ v ∉ A) := by
  have hx : x ∉ S := fun h => (hn x h).ne rfl
  have hcl : G.IsClique (insert x S : Finset W) := by
    rw [Finset.coe_insert]
    exact se.clique.insert fun y hy _ => hn y hy
  have hs : Safe G c a (insert x S) :=
    se.safe.grow fun y hy hy' => (Finset.mem_insert.mp hy).resolve_left fun e => hg (e ▸ hy')
  have hl (j) : load c (insert x S) j ≤ row t i none j ∧
      (row t i none j ≤ quota t j ∨ load c (insert x S) j = row t i none j) := by
    rw [load_insert c hx,se.load_eq,he]
    cases j with
    | none => simp [row,quota,ht,hi]
    | some j => by_cases hh : i = some j <;> simp [row,quota,hh]
  obtain ⟨T,hu,hT,hnew,hl'⟩ := P.complete (P.row_sum i none).le ha hcl hs
    (fun j => (hl j).1) fun j => (hl j).2
  have hh := funext hl'
  refine ⟨T,G.isNClique_iff.mpr ⟨hT,by rw [← load_sum c,hh,P.row_sum]⟩,
    one_last c (hu (Finset.mem_insert_self _ _)) he ?_,hh,?_⟩
  · rw [hh]
    simp [row,quota,hi,ht]
  · intro v hv
    rcases hnew v hv with h|h
    · exact (Finset.mem_insert.mp h).imp_right Or.inl
    exact Or.inr (Or.inr h.1)

include L F b in
theorem Profile.first_parity (ht : t = 2) {u : J} (hi : src u ≠ none) (hj : dst u = none)
    (hd : Disjoint D (Finset.univ.biUnion E ∪ ∅)) (he : load c D = f) :
    ∃ U k, Remaining G c d t a h N D U k := by
  have hk (j) (hm : j ∉ Finset.univ.erase u) : src j ≠ none := by
    have hh : j = u := by simpa using hm
    exact hh.symm ▸ hi
  obtain ⟨U,k,V⟩ := P.prepare F L b (by simp) (by simp) hd he hk
  have ho := P.pending_odd F L V he ht hi hj
  have hs : quota t (src u) = 1 := by
    cases e : src u with
    | none => exact (hi e).elim
    | some i => rfl
  have se := b.seed u hs
  obtain ⟨x,hx,had⟩ := P.primary_removable ht Finset.sdiff_subset
    (le_trans (by omega) (P.last_room V ht)) ho
    (S := E u) (fun _ hy h => hi ((mem_cell.mp (se.sub hy)).symm.trans h)) se.size
  obtain ⟨hm,hpair⟩ := mem_removable.mp hx
  obtain ⟨hxc,hn⟩ := Finset.mem_sdiff.mp hm
  have hg := V.clear x hxc (fun h => hn (Finset.mem_union_left _ h))
    (fun h => hn (Finset.mem_union_right _ h)) (by simp)
  have ha : (U ∪ D).card ≤ h :=
    (Finset.card_union_le _ _).trans (by have := V.room; omega)
  obtain ⟨T,hT,hl,hlt,hnew⟩ := P.close_first ht hi se (mem_cell.mp hxc) hg had ha
  have eu := V.edge u (Finset.notMem_erase _ _)
  have ed : Disjoint D (E u) := hd.mono_right ((Finset.subset_biUnion_of_mem E
    (Finset.mem_univ _)).trans Finset.subset_union_left)
  have hdis : Disjoint (U ∪ D) T := by
    refine Finset.disjoint_right.mpr fun y hy hu => ?_
    rcases hnew y hy with rfl|h|h
    · exact hn hu
    · exact Finset.disjoint_right.mp (Finset.disjoint_union_left.mpr ⟨eu,ed⟩) h hu
    exact h hu
  obtain ⟨hu,hd'⟩ := Finset.disjoint_union_left.mp hdis
  have hdu := Finset.disjoint_union_left.mpr ⟨V.away,hd'.symm⟩
  refine ⟨U ∪ T,k+1,V.tiles.join (tiled_single hT) hu,hdu,?_,
    P.count_final F L he hdu ?_,?_,fun _ => by rw [last_after c hl]; exact hpair⟩
  · rw [Finset.card_union_of_disjoint hu,hT.card_eq]
    have := V.room
    omega
  · intro i
    have hv := V.equation i
    have hem (g : J → Option I) : (cell g i).card =
        load g (Finset.univ.erase u) i + if g u = i then 1 else 0 := by
      rw [← load_univ,← load_insert g (Finset.notMem_erase u Finset.univ) _,Finset.insert_erase
        (Finset.mem_univ u)]
    rw [load_union c hu,hlt,hem dst,hem src,hj,add_mul,one_mul]
    have := P.row_eq (src u) none i
    omega
  · intro y hy
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hy
    exact V.clear y hm (fun hy => hn (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
      (fun hy => hn (Finset.mem_union_right _ hy)) (by simp)

end Papers.Paper01.KimLiu
