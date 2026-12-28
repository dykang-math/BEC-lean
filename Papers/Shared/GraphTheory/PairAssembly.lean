module

public import Papers.Shared.GraphTheory.NonedgePairing

@[expose] public section

noncomputable section

namespace Papers.Shared.DenseMatching

open scoped Classical

open SimpleGraph Papers.Shared.Draws

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W A B : Finset V} {d : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Split.symm (h : Split G W A B d) : Split G W B A d :=
  ⟨(Finset.union_comm _ _).trans h.union,h.disjoint.symm,h.oddB,h.oddA,h.sizeB,h.sizeA,
    fun _ hy _ hx => (h.cross _ hx _ hy).symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Paired.join (ha : Paired G A) (hb : Paired G B) (hd : Disjoint A B) :
    Paired G (A ∪ B) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  refine ⟨fun x => if x ∈ A then f x else g x, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨hm,he,hn,ha⟩ := hf x h
    simp only [ite_eq_left h,ite_eq_left hm]
    exact ⟨Finset.mem_union_left _ hm,he,hn,ha⟩
  obtain ⟨hm,he,hn,ha⟩ := hg x h
  simp only [ite_eq_right (Finset.disjoint_right.mp hd h),ite_eq_right (Finset.disjoint_right.mp hd hm)]
  exact ⟨Finset.mem_union_right _ hm,he,hn,ha⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem paired_image {f : V → V} (hi : Set.InjOn f ↑A)
    (hd : Disjoint A (A.image f)) (ha : ∀ x ∈ A, ¬ G.Adj x (f x)) :
    Paired G (A ∪ A.image f) := by
  let m := fun y => if hy : y ∈ A.image f then (Finset.mem_image.mp hy).choose else f y
  have h₁ (x : V) (hx : x ∈ A) : m x = f x :=
    dite_eq_right (Finset.disjoint_left.mp hd hx)
  have h₂ (x : V) (hx : x ∈ A) : m (f x) = x := by
    have hh := Finset.mem_image_of_mem f hx
    rw [show m (f x) = (Finset.mem_image.mp hh).choose from dite_eq_left hh]
    exact hi (Finset.mem_image.mp hh).choose_spec.1 hx (Finset.mem_image.mp hh).choose_spec.2
  refine ⟨m,fun y hy => ?_⟩
  have hn (x : V) (hx : x ∈ A) : x ≠ f x :=
    fun he => Finset.disjoint_left.mp hd hx (Finset.mem_image.mpr ⟨x,hx,he.symm⟩)
  rcases Finset.mem_union.mp hy with h|h
  · rw [h₁ y h,h₂ y h]
    exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem f h),rfl,hn _ h,ha _ h⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  rw [h₂ x hx,h₁ x hx]
  exact ⟨Finset.mem_union_left _ hx,rfl,(hn _ hx).symm,fun h => ha _ hx h.symm⟩

omit [DecidableRel G.Adj] in
theorem even_of_closed (h : ∀ c : G.ConnectedComponent, Even (Nat.card ↥c.supp))
    (ha : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A) : Even A.card := by
  let F := A.image G.connectedComponentMk
  let S := fun c : G.ConnectedComponent => c.supp.toFinset
  have hp : (F : Set G.ConnectedComponent).PairwiseDisjoint S := by
    intro c _ b _ hne
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
        (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
  have hc (x : V) (hx : x ∈ A) (y : V) (hr : G.Reachable x y) : y ∈ A := by
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hx
    | tail _ h ih => exact ha _ ih _ h
  have hu : F.biUnion S = A := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨c,hc',hx⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc'
      exact hc _ hy _ (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp
        (Set.mem_toFinset.mp hx)).symm)
    exact fun hx => ⟨G.connectedComponentMk x,Finset.mem_image_of_mem _ hx,
      Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)⟩
  rw [← hu,Finset.card_biUnion hp]
  refine Finset.even_sum _ fun c _ => ?_
  simpa only [S,Set.toFinset_card,Nat.card_eq_fintype_card] using h c

omit [DecidableRel G.Adj] in
theorem Split.not_even (h : Split G Finset.univ A B d)
    (hc : ∀ c : Gᶜ.ConnectedComponent, Even (Nat.card ↥c.supp)) : False := by
  apply (Nat.not_even_iff_odd.mpr h.oddA)
  refine even_of_closed hc fun x hx y hy => ?_
  have hy' : y ∈ A ∪ B := h.union.symm ▸ Finset.mem_univ y
  exact (Finset.mem_union.mp hy').resolve_right fun hb =>
    ((G.compl_adj ..).mp hy).2 (h.cross x hx y hb)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Split.sides (h : Split G W A B d) {x : V} : x ∈ W ↔ x ∈ A ∨ x ∈ B := by
  rw [← h.union,Finset.mem_union]

end Papers.Shared.DenseMatching
