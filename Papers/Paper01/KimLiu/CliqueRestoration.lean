module

public import Papers.Paper01.KimLiu.BoundedReduction

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- N disjoint cliques of order r in an allowed set. Cover follows from the order. -/
def Factor {W : Type} (G : SimpleGraph W) (A : Finset W) (r N : ℕ) : Prop :=
  ∃ Q : Finset (Finset W), Q.card = N ∧
    (∀ C ∈ Q, C ⊆ A ∧ G.IsNClique r C) ∧ (Q : Set (Finset W)).PairwiseDisjoint id

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I] {H : SimpleGraph V}
  {G : SimpleGraph W} {d t n N : ℕ} {c : W → Option I}

def core (d : ℕ) (H : SimpleGraph V) := H.induce (flex d H : Set V)

theorem core_degree [DecidableRel H.Adj] (hd : H.maxDegree ≤ d) (x : ↥(flex d H)) :
    (core d H).degree x ≤ d := by
  unfold core
  have hm := SimpleGraph.degree_induce_of_neighborSet_subset (G := H)
    (s := (flex d H : Set V)) (v := x) (fun _ h => flex_neighbor hd x.property h)
  convert hm.le.trans ((H.degree_le_maxDegree _).trans hd) using 2

/-- Extend over all clique components at once. No edges join the two domains. -/
theorem restore_rigid [DecidableRel H.Adj] (hd : H.maxDegree ≤ d)
    (a : ↥(flex d H) → W) (ha : Function.Injective a)
    (he : ∀ x y, (core d H).Adj x y → G.Adj (a x) (a y))
    (hf : Factor G (Finset.univ \ Finset.univ.image a) (d+1) (rigid d H).card)
    : Contains G H := by
  obtain ⟨Q,hQ,hcl,hdis⟩ := hf
  let e : ↥(rigid d H) ≃ ↥Q := Finset.equivOfCardEq hQ.symm
  let p (C : ↥(rigid d H)) : ↥C.val ≃ ↥(e C).val :=
    Finset.equivOfCardEq ((mem_rigid.mp C.property).2.trans
      ((G.isNClique_iff.mp (hcl _ (e C).property).2).2.symm))
  have cover (x : V) (hx : x ∉ flex d H) : ∃ C : ↥(rigid d H), x ∈ C.val := by
    by_contra h
    exact hx (mem_flex.mpr fun s hs hm => h ⟨⟨s,hs⟩,hm⟩)
  let f (x : V) : W := if hx : x ∈ flex d H then a ⟨x,hx⟩ else
    (p (cover x hx).choose ⟨x,(cover x hx).choose_spec⟩).val
  have fa (x : ↥(flex d H)) : f x = a x := by simp [f,x.property]
  have fp (C : ↥(rigid d H)) (x : ↥C.val) : f x = (p C x).val := by
    have hx : x.val ∉ flex d H := fun h => mem_flex.mp h _ C.property x.property
    have hc : (cover x hx).choose = C := by
      apply Subtype.ext
      by_contra hn
      exact Finset.disjoint_left.mp (rigid_disjoint hd (cover x hx).choose.property C.property hn)
        (cover x hx).choose_spec x.property
    dsimp only [f]
    rw [dite_eq_right hx]
    have key (D : ↥(rigid d H)) (hD : x.val ∈ D.val) (hDC : D = C) :
        (p D ⟨x.val,hD⟩).val = (p C x).val := by subst D; rfl
    exact key _ _ hc
  have inj (x y : V) (hxy : f x = f y) : x = y := by
    have outside (C : ↥(rigid d H)) (b : ↥C.val) (z : ↥(flex d H)) : f z ≠ f b := by
      rw [fa, fp C]
      intro h
      exact (Finset.mem_sdiff.mp ((hcl _ (e C).property).1 (p C b).property)).2
        (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,h⟩)
    by_cases hx : x ∈ flex d H
    · by_cases hy : y ∈ flex d H
      · exact congrArg Subtype.val (ha ((fa ⟨x,hx⟩).symm.trans (hxy.trans (fa ⟨y,hy⟩))))
      · obtain ⟨C,hC⟩ := cover y hy
        exact (outside C ⟨y,hC⟩ ⟨x,hx⟩ hxy).elim
    obtain ⟨C,hC⟩ := cover x hx
    by_cases hy : y ∈ flex d H
    · exact (outside C ⟨x,hC⟩ ⟨y,hy⟩ hxy.symm).elim
    obtain ⟨D,hD⟩ := cover y hy
    have h' := (fp C ⟨x,hC⟩).symm.trans (hxy.trans (fp D ⟨y,hD⟩))
    have hcd : C = D := by
      by_contra hn
      exact Finset.disjoint_left.mp (hdis (e C).property (e D).property
        (fun h => hn (e.injective (Subtype.ext h)))) (p C ⟨x,hC⟩).property
        (h'.symm ▸ (p D ⟨y,hD⟩).property)
    subst D
    exact congrArg Subtype.val ((p C).injective (Subtype.ext h'))
  refine ⟨f,fun {x y} => inj x y,fun x y hxy => ?_⟩
  by_cases hx : x ∈ flex d H
  · have hy := flex_neighbor hd hx hxy
    rw [show f x = _ from fa ⟨x,hx⟩,show f y = _ from fa ⟨y,hy⟩]
    exact he _ _ hxy
  obtain ⟨C,hC⟩ := cover x hx
  have hD := rigid_neighbor hd C.property hC hxy
  apply (G.isNClique_iff.mp (hcl _ (e C).property).2).1 _ _
    (fun h => hxy.ne (inj x y h))
  · exact (fp C ⟨x,hC⟩).symm ▸ (p C ⟨x,hC⟩).property
  · exact (fp C ⟨y,hD⟩).symm ▸ (p C ⟨y,hD⟩).property

end Papers.Paper01.KimLiu
