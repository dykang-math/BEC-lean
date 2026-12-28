module

public import Papers.Paper01.LinkedVisits

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared.Listed

universe u
variable {P J : Type*} {X V : Type u} [Fintype P] [Fintype J] [Fintype X] [Fintype V]
  {q W ε : ℝ} {D : Partition P J q} {K : SimpleGraph X}
  {E : J → Set (PairDraw P X V)}

/-- For each root keep the distinct cylinders, not one copy per witness. -/
def family (D : Partition P J q) (K : SimpleGraph X) (E : J → Set (PairDraw P X V))
    (j : J) : Finset (Finset (PairDraw P X V)) :=
  (Finset.univ.filter fun z => z ∈ E j).image fun z => box (exposed D K z.1 j) z

abbrev Piece (D : Partition P J q) (K : SimpleGraph X) (E : J → Set (PairDraw P X V)) :=
  Σ j, ↥(family D K E j)

omit [Fintype J] in
theorem Piece.has_rep (i : Piece D K E) : ∃ z ∈ E i.1, box (exposed D K z.1 i.1) z = i.2.val := by
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp i.2.property
  exact ⟨z,(Finset.mem_filter.mp hz).2,he⟩

def Piece.rep (i : Piece D K E) := Classical.choose i.has_rep

def Piece.area (i : Piece D K E) := exposed D K i.rep.1 i.1

omit [Fintype J] in
theorem Piece.good_rep (i : Piece D K E) :
    i.rep ∈ E i.1 ∧ box i.area i.rep = i.2.val :=
  Classical.choose_spec i.has_rep

omit [Fintype J] in
theorem Piece.replay (i : Piece D K E) {w : PairDraw P X V} (hw : w ∈ box i.area i.rep) :
    Replay D K i.1 i.rep.1 i.rep.2 w.1 w.2 :=
  ⟨(Finset.mem_product.mp hw).1, (Finset.mem_product.mp hw).2⟩

omit [Fintype J] in
theorem Piece.canonical (i : Piece D K E) {w : PairDraw P X V} (hw : w ∈ box i.area i.rep) :
    box (exposed D K w.1 i.1) w = i.2.val := by
  have h := i.replay hw
  rw [← i.good_rep.2, box, box, exposed_stable D K h.row,
    prescription_eq h.row, prescription_eq h.col]
  rfl

omit [Fintype J] in
theorem Piece.unique {i l : Piece D K E} {w : PairDraw P X V} (hj : i.1 = l.1)
    (hi : w ∈ box i.area i.rep) (hl : w ∈ box l.area l.rep) : i = l := by
  have he := i.canonical hi
  rw (occs := .pos [1]) [hj] at he
  rw [l.canonical hl] at he
  rcases i with ⟨j,A⟩
  rcases l with ⟨k,B⟩
  change j = k at hj
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext he.symm)

omit [Fintype J] in
theorem Piece.subset (i : Piece D K E) (hl : Determined D K E) :
    (box i.area i.rep : Set (PairDraw P X V)) ⊆ E i.1 := by
  intro w hw
  exact (hl _ _ _ _ _ (i.replay hw)).mp i.good_rep.1

omit [Fintype J] in
theorem piece_cover {j : J} {w : PairDraw P X V} (hw : w ∈ E j) :
    ∃ i : Piece D K E, i.1 = j ∧ w ∈ box i.area i.rep := by
  have hm : box (exposed D K w.1 j) w ∈ family D K E j :=
    Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  let i : Piece D K E := ⟨j,_,hm⟩
  refine ⟨i,rfl,?_⟩
  rw [i.good_rep.2]
  exact mem_box.mpr ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- Disjointness is needed only within each root. The area is random,
but is fixed again as soon as the corresponding piece occurs. -/
theorem visits_pieces_le (hl : Determined D K E) (p : P) (w : PairDraw P X V) :
    ∑ i : Piece D K E, flag (w ∈ box i.area i.rep ∧ p ∈ i.area) ≤
      visits D K E (D.slot p) w := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : ∃ A : ↥(family D K E j), w ∈ A.val
  · obtain ⟨A,ha⟩ := he
    let i : Piece D K E := ⟨j,A⟩
    have hi : w ∈ box i.area i.rep := by rw [i.good_rep.2]; exact ha
    rw [Fintype.sum_eq_single A]
    · change flag (w ∈ box i.area i.rep ∧ p ∈ i.area) ≤ _
      by_cases h : p ∈ i.area
      · have hb : w ∈ E j := i.subset hl hi
        have hd : Linked D K w.1 (D.slot p) j := by
          apply linked_symm D K
          rw [← mem_exposed, exposed_stable D K (i.replay hi).row]
          exact h
        apply (flag_le_one _).trans_eq
        simp [flag,hb,hd]
      · rw [flag, ite_eq_right (fun ht => h ht.2)]
        exact flag_nonneg _
    · intro B hB
      let l : Piece D K E := ⟨j,B⟩
      have h : w ∉ box l.area l.rep := fun hb => hB
        (eq_of_heq (Sigma.mk.inj (Piece.unique (i := l) (l := i) rfl hb hi)).2)
      exact ite_eq_right (fun ht => h ht.1)
  · apply le_trans _ (flag_nonneg _)
    apply le_of_eq (Finset.sum_eq_zero ?_)
    intro A _
    let i : Piece D K E := ⟨j,A⟩
    have h : w ∉ box i.area i.rep := by
      rw [i.good_rep.2]
      exact fun ha => he ⟨A,ha⟩
    exact ite_eq_right (fun ht => h ht.1)

end Papers.Paper01.Blocks
