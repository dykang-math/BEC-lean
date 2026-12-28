module

public import Papers.Shared.GraphTheory.TutteRemainder
public import Papers.Shared.Probability.IndependentDraw

@[expose] public section

noncomputable section

namespace Papers.Shared.DenseMatching

open scoped Classical

open SimpleGraph Papers.Shared.Draws

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W A B : Finset V} {d : ℕ}

/-- Pair all vertices of W along nonedges of G. Nothing is required outside W. -/
def Paired (G : SimpleGraph V) (W : Finset V) :=
  ∃ m : V → V, ∀ x ∈ W, m x ∈ W ∧ m (m x) = x ∧ x ≠ m x ∧ ¬ G.Adj x (m x)

/-- A complete join in G with both parts odd. -/
structure Split (G : SimpleGraph V) (W A B : Finset V) (d : ℕ) : Prop where
  union : A ∪ B = W
  disjoint : Disjoint A B
  oddA : Odd A.card
  oddB : Odd B.card
  sizeA : d + 1 ≤ A.card
  sizeB : d + 1 ≤ B.card
  cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y

abbrev allowed (G : SimpleGraph V) (W : Finset V) := Gᶜ.induce (W : Set V)

omit [Fintype V] [DecidableRel G.Adj] in
theorem of_matching {M : (allowed G W).Subgraph} (hm : M.IsPerfectMatching) :
    Paired G W := by
  have h := Subgraph.isPerfectMatching_iff.mp hm
  choose f hf using fun x => (h x).exists
  let m : V → V := fun x => if hx : x ∈ W then (f ⟨x,hx⟩).val else x
  have he (x : ↥W) : m x.val = (f x).val := dite_eq_left x.property
  refine ⟨m, fun x hx => ?_⟩
  let y : ↥W := ⟨x,hx⟩
  change m y.val ∈ W ∧ m (m y.val) = y.val ∧ y.val ≠ m y.val ∧ ¬ G.Adj y.val (m y.val)
  rw [he,he,(h (f y)).unique (hf _) (M.symm.symm _ _ (hf y))]
  exact ⟨(f y).property,rfl,(G.compl_adj _ _).mp (induce_adj.mp (M.adj_sub (hf y)))⟩

theorem degree_allowed (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : ↥W) :
    (allowed G W).degree x + (zone G x.val ∩ W).card = W.card := by
  let f : ↥W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : ((allowed G W).neighborFinset x).map f = W \ (zone G x.val ∩ W) := by
    ext y
    simp only [Finset.mem_map,mem_neighborFinset,allowed,induce_adj,compl_adj,
      Finset.mem_sdiff,Finset.mem_inter,mem_zone]
    constructor
    · rintro ⟨z,⟨hne,hna⟩,rfl⟩
      exact ⟨z.property,fun h => h.1.elim (fun h => hne h.symm) hna⟩
    · rintro ⟨hy,h⟩
      exact ⟨⟨y,hy⟩,⟨fun h' => h ⟨Or.inl h'.symm,hy⟩,fun h' => h ⟨Or.inr h',hy⟩⟩,rfl⟩
  rw [← card_neighborFinset_eq_degree,← Finset.card_map (f := f),he,
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right]

theorem paired_of_dense (he : Even W.card)
    (hd : ∀ x ∈ W, 2*(zone G x ∩ W).card ≤ W.card) : Paired G W := by
  have h : Fintype.card ↥(W : Set V) = W.card := Fintype.card_coe W
  obtain ⟨M,hm⟩ := half_degree (G := allowed G W) (h.symm ▸ he) fun x => by
    rw [h]
    have := hd x.val x.property
    have := degree_allowed G W x
    omega
  exact of_matching hm

def liftSet {V : Type*} {W : Finset V} (S : Set ↥W) : Finset V :=
  (Set.toFinite S).toFinset.map ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype V] in
theorem lift_card (S : Set ↥W) : (liftSet S).card = S.ncard := by
  rw [liftSet,Finset.card_map,Set.ncard_eq_toFinset_card]

omit [Fintype V] [DecidableRel G.Adj] in
theorem lift_clique {S : Set ↥W} (h : (allowed G W).IsIndepSet S) :
    G.IsClique ↑(liftSet S) := by
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
  by_contra hn
  exact h ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb) (fun he => hne (he ▸ rfl))
    (induce_adj.mpr ((G.compl_adj ..).mpr ⟨hne,hn⟩))

omit [Fintype V] [DecidableRel G.Adj] in
theorem lift_split {S : Set ↥W} (hs : Odd S.ncard) (ht : Odd Sᶜ.ncard)
    (ha : d+1 ≤ S.ncard) (hb : d+1 ≤ Sᶜ.ncard)
    (hc : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ (allowed G W).Adj x y) :
    Split G W (liftSet S) (liftSet Sᶜ) d := by
  refine ⟨?_,?_,by rwa [lift_card],by rwa [lift_card],by rwa [lift_card],by rwa [lift_card],?_⟩
  · ext x
    rw [Finset.mem_union]
    constructor
    · rintro (h|h)
      all_goals
        obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
        exact a.property
    intro hx
    by_cases h : (⟨x,hx⟩ : ↥W) ∈ S
    · exact Or.inl (Finset.mem_map.mpr ⟨⟨x,hx⟩,(Set.Finite.mem_toFinset _).mpr h,rfl⟩)
    exact Or.inr (Finset.mem_map.mpr ⟨⟨x,hx⟩,(Set.Finite.mem_toFinset _).mpr h,rfl⟩)
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hy
    have he' : b = a := Subtype.ext he
    subst b
    exact ((Set.Finite.mem_toFinset _).mp hb) ((Set.Finite.mem_toFinset _).mp ha)
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
  have hn : a ≠ b := fun h => ((Set.Finite.mem_toFinset _).mp hb) (h ▸ (Set.Finite.mem_toFinset _).mp ha)
  by_contra h
  exact hc a ((Set.Finite.mem_toFinset _).mp ha) b ((Set.Finite.mem_toFinset _).mp hb)
    (induce_adj.mpr ((G.compl_adj ..).mpr ⟨fun he => hn (Subtype.ext he),h⟩))

/-- The obstruction to pairing a subset along nonedges is a complete join. -/
theorem paired_or_split (he : Even W.card) (hn : W.card ≤ 3*d)
    (hd : ∀ x ∈ W, d + (zone G x ∩ W).card ≤ W.card)
    (ha : G.cliqueNum ≤ d) : Paired G W ∨ ∃ A B, Split G W A B d := by
  have h : Fintype.card ↥(W : Set V) = W.card := Fintype.card_coe W
  have hh (x : ↥W) : d ≤ (allowed G W).degree x := by
    have := hd x.val x.property
    have := degree_allowed G W x
    omega
  have hcl (S : Set ↥W) (hi : (allowed G W).IsIndepSet S) : S.ncard ≤ d := by
    rw [← lift_card]
    exact (lift_clique hi).card_le_cliqueNum.trans ha
  rcases matching_or_cut (h.symm ▸ he) (h.trans_le hn) hh hcl with ⟨M,hm⟩|⟨S,h₁,h₂,ha,hb,hc⟩
  · exact Or.inl (of_matching hm)
  exact Or.inr ⟨_,_,lift_split h₁ h₂ ha hb hc⟩

end Papers.Shared.DenseMatching
