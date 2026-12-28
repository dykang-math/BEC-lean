module

public import Papers.Paper01.KimLiu.DeletionBudget

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- After the ordinary copies, K consists of the rows already served.
    The unused primary edges and the optional bridge are still available. -/
structure Prepared {W I J : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (d t a h : ℕ) (src dst : J → Option I) (E : J → Finset W)
    (K : Finset J) (D R U : Finset W) (k : ℕ) : Prop where
  tiles : Tiled G (d+1) k U
  room : D.card + U.card + R.card + (d+1) ≤ h
  away : Disjoint U D
  spare : Disjoint U R
  edge : ∀ j ∉ K, Disjoint U (E j)
  clear : ∀ x ∈ cell c none, x ∉ U → x ∉ D → x ∉ R → x ∉ exceptional G c a
  equation : ∀ i, load c U i + load dst K i = k * quota t i + load src K i



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

omit [Fintype I] [Fintype J] in
theorem Booking.separate (b : Booking G c t a src E) {j : J} (hj : j ∉ K) :
    Disjoint (K.biUnion E) (E j) :=
  Disjoint.symm ((Finset.disjoint_biUnion_right _ _ _).mpr fun i hi =>
    b.disjoint (Set.mem_univ j) (Set.mem_univ i) (fun e => hj (e.symm ▸ hi)))

include P F L

/-- The forbidden set D may be chosen after the booking. -/
theorem Profile.prepare (b : Booking G c t a src E) (hr : R.card ≤ 3)
    (hs : Disjoint R (Finset.univ.biUnion E)) (hd : Disjoint D (Finset.univ.biUnion E ∪ R))
    (he : load c D = f) (hk : ∀ j ∉ K, src j ≠ none) :
    ∃ U k, Prepared G c d t a h src dst E K D R U k := by
  let Z := Finset.univ.biUnion E ∪ R ∪ D
  let C := (cell c none ∩ exceptional G c a) \ Z
  have hD := P.deletions_small F he
  have hC := (Finset.card_le_card (show C ⊆ exceptional G c a from
    Finset.sdiff_subset.trans Finset.inter_subset_right)).trans P.rare
  have hZ : Z.card ≤ 2*Fintype.card J + 3 + a :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add b.card hr)) hD)
  have hB := P.deletion_budget L
  rw [Budget,add_mul,add_mul,one_mul] at hB
  have hK := Nat.mul_le_mul_right (d+1) (Finset.card_le_univ K)
  have hb := Nat.mul_le_mul_right (d+1) hC
  obtain ⟨A,hA,hc,ha,hl⟩ := P.cover_set (S := C)
    (Finset.sdiff_subset.trans Finset.inter_subset_left) (Z := Z ∪ C)
    Finset.subset_union_right ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))
  have haf : Disjoint A Z := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    exact (ha x hx).elim (fun hh => (Finset.mem_sdiff.mp hh).2 hx')
      fun hh => hh (Finset.mem_union_left _ hx')
  have hall : Finset.univ.biUnion E ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
  have hsub : K.biUnion E ⊆ Z :=
    (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ K)).trans hall
  have ha' := hA.size
  obtain ⟨T,hT,ht,hn,hl'⟩ := P.cover_rows L b (hsub.trans (Finset.subset_union_left (s₂ := A)))
    ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))
  have hd' : Disjoint A T := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    exact (hn x hx').elim (fun he => Finset.disjoint_left.mp haf hx (hsub he))
      fun hh => hh (Finset.mem_union_right _ hx)
  have hdis (Y : Finset W) (hy : Y ⊆ Z) (he : Disjoint (K.biUnion E) Y) :
      Disjoint (A ∪ T) Y := by
    refine Finset.disjoint_union_left.mpr ⟨haf.mono_right hy,Finset.disjoint_left.mpr ?_⟩
    intro x hx hx'
    exact (hn x hx).elim (fun he' => Finset.disjoint_left.mp he he' hx')
      fun hh => hh (Finset.mem_union_left _ (hy hx'))
  have hall' : K.biUnion E ⊆ Finset.univ.biUnion E :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ K)
  refine ⟨A ∪ T,C.card+K.card,hA.join hT hd',?_,
    hdis D Finset.subset_union_right (hd.symm.mono_left (hall'.trans Finset.subset_union_left)),
    hdis R (Finset.subset_union_right.trans Finset.subset_union_left) (hs.symm.mono_left hall'),
    fun j hj => hdis _ ((Finset.subset_biUnion_of_mem E (Finset.mem_univ j)).trans hall)
      (b.separate hj),?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd',ha',hT.size]
    omega
  · intro x hx hx' hD' hR' hex
    have hh : x ∈ Z := by
      by_contra h
      exact hx' (Finset.mem_union_left _ (hc (Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hx,hex⟩,h⟩)))
    have hE := ((Finset.mem_union.mp ((Finset.mem_union.mp hh).resolve_right hD')).resolve_right hR')
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hE
    have hj' : j ∉ K := fun h => hx' (Finset.mem_union_right _ (ht (Finset.mem_biUnion.mpr ⟨j,h,hj⟩)))
    by_cases hq : quota t (src j) = 1
    · exact hk _ hj' ((mem_cell.mp ((b.seed _ hq).sub hj)).symm.trans (mem_cell.mp hx))
    simp [b.skip _ hq] at hj
  · intro i
    rw [load_union c hd',hl,add_mul,add_assoc,hl',add_assoc]

end Papers.Paper01.KimLiu
