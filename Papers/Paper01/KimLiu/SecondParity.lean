module

public import Papers.Paper01.KimLiu.FirstParity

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

variable {u v w : W}

omit [Fintype I] in
theorem Bridge.ends (b : Bridge G c a h u v w) :
    ({u,v,w} : Finset W) ⊆ cell c none ∧ ({u,v,w} : Finset W).card ≤ 3 := by
  refine ⟨Finset.insert_subset (mem_cell.mpr b.center) (Finset.insert_subset
    (mem_cell.mpr b.left) (Finset.singleton_subset_iff.mpr (mem_cell.mpr b.right))),?_⟩
  exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_pair b.diff])

omit [Fintype I] in
theorem pair_seed (he : G.Adj u v) (hu : c u = none) (hv : c v = none)
    (hg : v ∉ exceptional G c a) : Seed G c a none 2 {u,v} := by
  have hm := mem_cell.mpr hu
  have hn := mem_cell.mpr hv
  refine ⟨Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hn),
    Finset.card_pair he.ne,?_,(seed_adj hm hn he (Or.inr (Or.inr hg))).2⟩
  rw [Finset.coe_insert,Finset.coe_singleton]
  exact SimpleGraph.isClique_pair.mpr fun _ => he

include P F L

theorem Profile.bridge_vertex (ht : t = 2) (hr : Bridge G c a h u v w)
    (V : Prepared G c d t a h src dst E Finset.univ D {u,v,w} U k)
    (hd : Disjoint D (Finset.univ.biUnion E ∪ {u,v,w})) (he : load c D = f) :
    ∃ x, Seed G c a none 2 {u,x} ∧ Disjoint (U ∪ D) {u,x} ∧
      Paired Gᶜ ((cell c none \ (U ∪ D)).erase u |>.erase x) := by
  let A := cell c none \ (U ∪ D)
  have ha : ({u,v,w} : Finset W) ⊆ A := by
    refine fun x hx => Finset.mem_sdiff.mpr ⟨hr.ends.1 hx,fun h => ?_⟩
    exact (Finset.mem_union.mp h).elim (Finset.disjoint_right.mp V.spare hx)
      (Finset.disjoint_right.mp hd (Finset.mem_union_right _ hx))
  have hu := ha (by simp : u ∈ ({u,v,w} : Finset W))
  have hv := ha (by simp : v ∈ ({u,v,w} : Finset W))
  have hw := ha (by simp : w ∈ ({u,v,w} : Finset W))
  have hm := P.end_counts F L V he none
  rw [quota,ht] at hm
  have hl := P.last_room V ht
  have hh := Finset.card_erase_add_one hu
  change A.card + k * 2 = _ at hm
  change 2*m + 2 ≤ A.card + _ at hl
  have ho : Odd (A.erase u).card := ⟨N-k-1,by omega⟩
  have hroom : 2*m+1 ≤ (A.erase u).card + 4*h := by omega
  have hor := P.one_removable ht ((Finset.erase_subset u A).trans Finset.sdiff_subset)
    hroom ho (Finset.mem_erase.mpr ⟨hr.edge_left.ne.symm,hv⟩)
    (Finset.mem_erase.mpr ⟨hr.edge_right.ne.symm,hw⟩) hr.diff hr.few
  have dis (x) (hx : x ∈ A) : Disjoint (U ∪ D) ({u,x} : Finset W) := by
    refine Finset.disjoint_right.mpr fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact (Finset.mem_sdiff.mp hu).2
    rw [Finset.mem_singleton.mp h]
    exact (Finset.mem_sdiff.mp hx).2
  rcases hor with hv'|hw'
  · exact ⟨v,pair_seed hr.edge_left hr.center hr.left hr.good_left,dis v hv,(mem_removable.mp hv').2⟩
  exact ⟨w,pair_seed hr.edge_right hr.center hr.right hr.good_right,dis w hw,(mem_removable.mp hw').2⟩

include b in
theorem Profile.second_parity (ht : t = 2) (hr : Bridge G c a h u v w)
    (hd : Disjoint D (Finset.univ.biUnion E ∪ {u,v,w})) (he : load c D = f) :
    ∃ U k, Remaining G c d t a h N D U k := by
  obtain ⟨U,k,V⟩ := P.prepare F L b hr.ends.2 (b.away ht.ge hr.ends.1) hd he
    (K := Finset.univ) (by simp)
  obtain ⟨x,hx,hdis,hpair⟩ := P.bridge_vertex F L ht hr V hd he
  have ha : (U ∪ D).card ≤ h :=
    (Finset.card_union_le _ _).trans (by have := V.room; omega)
  obtain ⟨T,hsub,hcl,hnew,hload⟩ := P.balanced hx ht.ge ha
  have ht' : Disjoint (U ∪ D) T := by
    refine Finset.disjoint_right.mpr fun y hy hu => ?_
    exact (hnew y hy).elim (fun h => Finset.disjoint_left.mp hdis hu h) fun h => h.1 hu
  obtain ⟨hu,hd'⟩ := Finset.disjoint_union_left.mp ht'
  have hdu := Finset.disjoint_union_left.mpr ⟨V.away,hd'.symm⟩
  refine ⟨U ∪ T,k+1,V.tiles.join (tiled_single hcl) hu,hdu,?_,
    P.count_final F L he hdu ?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hu,hcl.card_eq]
    have := V.room
    omega
  · intro i
    have hv := V.equation i
    rw [load_univ,load_univ] at hv
    rw [load_union c hu,hload,add_mul,one_mul]
    omega
  · intro y hy
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hy
    intro hy'
    apply V.clear y hm (fun hy => hn (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
      (fun hy => hn (Finset.mem_union_right _ hy)) _ hy'
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (hsub (by simp))))
    · exact hr.good_left hy'
    exact hr.good_right hy'
  · intro _
    have heq : T ∩ cell c none = {u,x} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_inter hsub hx.sub)
      rw [← load_eq,hload,quota,ht,hx.size]
    have eq : cell c none \ (U ∪ T ∪ D) = ((cell c none \ (U ∪ D)).erase u).erase x := by
      ext y
      have hy := Finset.ext_iff.mp heq y
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hy
      simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
      tauto
    rwa [eq]

end Papers.Paper01.KimLiu
