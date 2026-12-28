module

public import Papers.Paper01.Coloring.PairSide

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.DenseMatching

omit [Fintype I] in
theorem Batch.dismiss (h : Batch s K G n T F C) (hi : i ∈ F) :
    Batch s K G n T (F.erase i) C ∧ vacant (F.erase i) C = vacant F C ∪ C i := by
  refine ⟨⟨fun _ hj => h.card _ (Finset.mem_of_mem_erase hj),
    fun _ _ _ hj hk => h.unique (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk),
    fun _ hj => h.good _ (Finset.mem_of_mem_erase hj)⟩,?_⟩
  ext x
  simp only [vacant,Finset.mem_union,Finset.mem_compl,Finset.mem_biUnion,Finset.mem_erase]
  constructor
  · intro hn
    apply or_iff_not_imp_right.mpr
    rintro hxi ⟨j,hj,hx⟩
    exact hn ⟨j,⟨by rintro rfl; contradiction,hj⟩,hx⟩
  rintro (hh|hh) ⟨j,⟨hne,hj⟩,hx⟩
  · exact hh ⟨j,hj,hx⟩
  exact hne (h.unique hj hi hx hh)

omit [Fintype I] in
theorem vacant_update (hi : i ∈ F) :
    vacant F (Function.update C i X) = vacant (F.erase i) C \ X := by
  ext x
  simp only [vacant,Finset.mem_compl,Finset.mem_biUnion,Finset.mem_sdiff,Finset.mem_erase]
  constructor
  · intro hh
    refine ⟨?_,fun h => hh ⟨i,hi,by rwa [Function.update_self]⟩⟩
    rintro ⟨j,⟨hne,hj⟩,hx⟩
    exact hh ⟨j,hj,by rwa [Function.update_of_ne hne]⟩
  rintro ⟨hh,h⟩ ⟨j,hj,hx⟩
  by_cases hji : j = i
  · subst j
    rw [Function.update_self] at hx
    contradiction
  rw [Function.update_of_ne hji] at hx
  exact hh ⟨j,⟨hji,hj⟩,hx⟩

omit [DecidableRel Γ.Adj] in
theorem Rare.move_short (h : Rare s G Γ n T B F C) (hi : i ∈ F)
    (hn : ∀ j ∈ F, (n j:ℝ) ≤ level s)
    (hx : X ⊆ vacant F C) (he : X.card = (C i).card) (hd : Disjoint X (col B i))
    (hf : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    Rare s G Γ n T B F (Function.update C i X) ∧
      vacant F (Function.update C i X) = (vacant F C ∪ C i) \ X := by
  obtain ⟨hh,hu⟩ := h.toBatch.dismiss hi
  have hm := he.trans (h.card i hi)
  have hb := hh.append (i := i) (Finset.notMem_erase _ _) hm
    (short_class (by rw [hm]; exact hn i hi) (Nat.cast_nonneg _) hf)
    (by rw [hu]; exact hx.trans Finset.subset_union_left)
  rw [Finset.insert_erase hi] at hb
  refine ⟨⟨hb,?_,?_⟩,by rw [vacant_update hi,hu]⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      intro x hx'
      rw [Function.update_self] at hx'
      exact fun h => Finset.disjoint_left.mp hd hx' (mem_col.mpr h)
    intro x hx'
    rw [Function.update_of_ne hji] at hx'
    exact h.allowed j hj _ hx'
  intro j hj _ _ _ x _
  exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
    (by rw [hb.card j hj]; exact hn _ hj)

end Papers.Paper01.Coloring
