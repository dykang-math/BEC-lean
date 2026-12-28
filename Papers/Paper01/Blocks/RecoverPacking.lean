module

public import Papers.Paper01.Blocks.GraphTests

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

variable {M : Finset (P × X)}

omit [Fintype V] in
theorem matching_equiv (hm : M ⊆ entries L)
    (hl : ∀ l, (M ∩ line L l).card = 1) :
    ∃ a : X ≃ P, ∀ x, (a x,x) ∈ M := by
  have hr (x : X) : ∃ p : P, (p,x) ∈ M := by
    obtain ⟨⟨p,y⟩,he⟩ := Finset.card_pos.mp (show 0 < (M ∩ row L x).card from
      Nat.zero_lt_one.trans_eq (hl (.inl x)).symm)
    obtain ⟨hi,hx⟩ := Finset.mem_inter.mp he
    have hy : y = x := ((mem_row L _ _).mp hx).2
    exact ⟨p,hy ▸ hi⟩
  choose a ha using hr
  have hi : Function.Injective a := by
    intro x y hxy
    have he := Finset.card_le_one.mp (hl (.inr (a y))).le
    exact congrArg Prod.snd (he _ (Finset.mem_inter.mpr
      ⟨ha x,(mem_col L _ _).mpr ⟨hm (ha x),hxy⟩⟩)
      _ (Finset.mem_inter.mpr ⟨ha y,(mem_col L _ _).mpr ⟨hm (ha y),rfl⟩⟩))
  exact ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr
    ⟨hi,Fintype.card_congr L.rows.symm⟩),ha⟩

theorem packing_with_lists (a : X ≃ V) (ha : IsPacking G F a)
    (hb : ∀ x y, y ∈ rowTargets G E x → a y ∉ colTargets F E (a x)) :
    AugmentedPacking G F E a := by
  cases E with
  | inl H =>
    intro x y hg hf
    rcases (addListedEdges_adj G H x y).mp hg with h|⟨_,h|h⟩
    · exact ha x y h hf
    · exact hb x y h ((F.mem_neighborFinset ..).mpr hf)
    exact hb y x h ((F.mem_neighborFinset ..).mpr hf.symm)
  | inr H =>
    intro x y hg hf
    rcases (addListedEdges_adj F H (a x) (a y)).mp hf with h|⟨_,h|h⟩
    · exact ha x y hg h
    · exact hb x y ((G.mem_neighborFinset ..).mpr hg) h
    exact hb y x ((G.mem_neighborFinset ..).mpr hg.symm) h

theorem packing_of_placement
    (h : Placement (graphProblem L π G F R E) (graphTests L π F T) s) :
    ConstrainedPacking s G F R T E := by
  obtain ⟨M,hm,hl,ht⟩ := h
  obtain ⟨hs,hf,hi⟩ := (feasible_iff _ _).mp hm
  obtain ⟨a,ha⟩ := matching_equiv hs hl
  have he := fun x => hs (ha x)
  have hh := fun x => Finset.disjoint_left.mp hf (ha x)
  have hp : IsPacking G F (a.trans π) := by
    intro x y hx hv
    apply hi _ (ha y) _ (ha x)
    rw [graph_clash (he x)]
    exact (clash_iff ..).mpr ⟨he y,hx,hv⟩
  refine ⟨a.trans π,hp,?_,packing_with_lists _ hp ?_,?_⟩
  · exact fun x hx => hh x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he x,hx⟩))
  · intro x y hx hv
    apply hh x
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨he x,⟨(a y,y),(rectangle_iff ..).mpr ⟨he y,hx,hv⟩⟩⟩)
  intro t ht'
  exact (Nat.cast_le.mpr (hits_le_inter a ha hs π _ _)).trans
    (ht _ (mem_graphTests.mpr ⟨t,ht',_,target_mem a he π F t.2,rfl⟩))

end Papers.Paper01.Blocks
