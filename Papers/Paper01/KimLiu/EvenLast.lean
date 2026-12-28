module

public import Papers.Paper01.KimLiu.DeletionReduction
public import Papers.Shared.GraphTheory.PairAssembly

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

/-- Nonedges of the complement are edges, for distinct endpoints. -/
theorem closed_miss (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (S : Finset W) :
    (Draws.zone Gᶜ x ∩ S).card = miss G x S := by
  unfold miss
  congr 1
  ext y
  rw [Finset.mem_inter,Draws.mem_zone,Finset.mem_filter,SimpleGraph.compl_adj]
  by_cases h : y = x
  · simp [h]
  simp [h,Ne.symm h,and_comm]

theorem pairable (he : Even U.card) (hm : ∀ x ∈ U, 2*miss G x U ≤ U.card) :
    Paired Gᶜ U := by
  apply paired_of_dense he
  intro x hx
  rw [closed_miss]
  exact hm x hx

/-- The independence test only concerns subsets of U. -/
theorem pair_cut (he : Even U.card) (hn : U.card ≤ 3*k)
    (hm : ∀ x ∈ U, k + miss G x U ≤ U.card)
    (ha : ∀ S ⊆ U, k < S.card → ∃ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    Paired Gᶜ U ∨ ∃ X Y, Split Gᶜ U X Y k := by
  have h : Fintype.card ↥(U : Set W) = U.card := Fintype.card_coe U
  have hh (x : ↥U) : k ≤ (allowed Gᶜ U).degree x := by
    have := hm _ x.property
    have hk := degree_allowed Gᶜ U x
    rw [closed_miss] at hk
    omega
  have hcl (S : Set ↥U) (hi : (allowed Gᶜ U).IsIndepSet S) : S.ncard ≤ k := by
    rw [← lift_card]
    by_contra! ht
    obtain ⟨x,hx,y,hy,hxy⟩ := ha (liftSet S)
      (by intro v hv; obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv; exact u.property) ht
    exact ((G.compl_adj _ _).mp (lift_clique hi hx hy hxy.ne)).2 hxy
  rcases matching_or_cut (h.symm ▸ he) (h.trans_le hn) hh hcl with ⟨M,hm⟩|⟨S,h₁,h₂,ha,hb,hc⟩
  · exact Or.inl (of_matching hm)
  exact Or.inr ⟨_,_,lift_split h₁ h₂ ha hb hc⟩

omit [DecidableRel G.Adj] [Fintype W] in
theorem pair_edge (hxy : G.Adj x y) : Paired Gᶜ {x,y} := by
  refine ⟨Equiv.swap x y,?_⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> simp [SimpleGraph.compl_adj,hxy,hxy.ne,hxy.symm,hxy.ne.symm]

omit [DecidableRel G.Adj] [Fintype W] in
theorem paired_factor (hp : Paired Gᶜ U) (hn : U.card = 2*N) : Factor G U 2 N := by
  induction N generalizing U with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    obtain ⟨f,hf⟩ := hp
    obtain ⟨hy,he,hne,hna⟩ := hf x hx
    have he' : G.Adj x (f x) := Classical.byContradiction fun h =>
      hna ((G.compl_adj _ _).mpr ⟨hne,h⟩)
    let T : Finset W := {x,f x}
    have hs : T ⊆ U := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact hx
      · rwa [Finset.mem_singleton.mp h]
    have ht : T.card = 2 := Finset.card_pair hne
    have hh : Paired Gᶜ (U \ T) := by
      refine ⟨f,fun y h => ?_⟩
      obtain ⟨hy,hny⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ha,hb,hc,hd⟩ := hf y hy
      refine ⟨Finset.mem_sdiff.mpr ⟨ha,?_⟩,hb,hc,hd⟩
      intro h
      apply hny
      rw [← hb]
      rcases Finset.mem_insert.mp h with h|h
      · simp [T,h]
      · rw [Finset.mem_singleton.mp h,he]
        simp [T]
    obtain ⟨Q,hq,hsq,hdis⟩ := ih hh (by have := Finset.card_sdiff_add_card_eq_card hs; omega)
    have hd (D) (hD : D ∈ Q) : Disjoint T D :=
      Finset.disjoint_left.mpr fun _ ht' hv => (Finset.mem_sdiff.mp ((hsq D hD).1 hv)).2 ht'
    have hn' : T ∉ Q := fun h => Finset.disjoint_left.mp (hd _ h)
      (show x ∈ T by simp [T]) (by simp [T])
    refine ⟨insert T Q,by rw [Finset.card_insert_of_notMem hn',hq],?_,?_⟩
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD
      · refine ⟨hs,G.isNClique_iff.mpr ⟨?_,ht⟩⟩
        simp only [T,Finset.coe_insert,Finset.coe_singleton]
        exact SimpleGraph.isClique_pair.mpr fun _ => he'
      exact ⟨(hsq D hD).1.trans Finset.sdiff_subset,(hsq D hD).2⟩
    · rw [Finset.coe_insert]
      exact hdis.insert (fun _ hD _ => hd _ hD)

end Papers.Paper01.KimLiu
