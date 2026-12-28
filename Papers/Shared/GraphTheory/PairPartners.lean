module

public import Papers.Shared.GraphTheory.PairAssembly
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

noncomputable section

namespace Papers.Shared.DenseMatching

open scoped Classical

open SimpleGraph Papers.Shared.Draws

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W A B : Finset V} {d : ℕ}

/-- Greedily choose an independent set with a bound on closed neighborhoods
inside the available set, including neighborhoods at earlier deletions. -/
theorem greedy_local {m : ℕ} (hd : 0 < d) (hc : m*d ≤ W.card)
    (hn : ∀ x ∈ W, (zone G x ∩ W).card ≤ d) :
    ∃ Y ⊆ W, Y.card = m ∧ ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y := by
  induction m generalizing W with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hc
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    let S := W \ (zone G x ∩ W)
    have hs : S ⊆ W := Finset.sdiff_subset
    have he : S.card + (zone G x ∩ W).card = W.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
    have hz := hn x hx
    obtain ⟨Y,hy,hc',hi⟩ := ih (W := S) (by omega) fun z h =>
      (Finset.card_le_card (Finset.inter_subset_inter_left hs)).trans (hn z (hs h))
    have ht (y : V) (h : y ∈ Y) : y ∉ zone G x :=
      fun hy' => (Finset.mem_sdiff.mp (hy h)).2 (Finset.mem_inter.mpr ⟨hy',hs (hy h)⟩)
    refine ⟨insert x Y,Finset.insert_subset hx (hy.trans hs),?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun hx => ht x hx (mem_zone.mpr (Or.inl rfl))),hc']
    intro y hy' z hz'
    rcases Finset.mem_insert.mp hy' with rfl|hyY
    · rcases Finset.mem_insert.mp hz' with rfl|hz'
      · exact G.loopless.irrefl _
      exact fun h => ht z hz' (mem_zone.mpr (Or.inr h))
    rcases Finset.mem_insert.mp hz' with rfl|hz'
    · exact fun h => ht y hyY (mem_zone.mpr (Or.inr h.symm))
    exact hi _ hyY _ hz'

/-- Match a small disjoint class to unused nonneighbors by Hall. -/
theorem choose_partners (ha : Disjoint A W)
    (hd : ∀ x ∈ A, A.card + (zone G x).card ≤ W.card) :
    ∃ U ⊆ W, U.card = A.card ∧ Paired G (A ∪ U) := by
  let L (x : ↥A) := W \ zone G x.val
  have hall (S : Finset ↥A) : S.card ≤ (S.biUnion L).card := by
    rcases S.eq_empty_or_nonempty with hs|⟨x,hx⟩
    · simp [hs]
    have hh := hd x.val x.property
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_coe]
    exact (Nat.le_sub_of_add_le hh).trans ((Finset.le_card_sdiff _ _).trans
      (Finset.card_le_card (Finset.subset_biUnion_of_mem L hx)))
  obtain ⟨g,hg,hg'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f : V → V := fun x => if hx : x ∈ A then g ⟨x,hx⟩ else x
  have he (x : V) (hx : x ∈ A) : f x = g ⟨x,hx⟩ := dite_eq_left hx
  have hi : Set.InjOn f ↑A := by
    intro x hx y hy he'
    rw [he x hx,he y hy] at he'
    exact congrArg Subtype.val (hg he')
  have hu : A.image f ⊆ W := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [he x hx]
    exact (Finset.mem_sdiff.mp (hg' ⟨x,hx⟩)).1
  refine ⟨A.image f,hu,Finset.card_image_of_injOn hi,paired_image hi (ha.mono_right hu) ?_⟩
  intro x hx
  rw [he x hx]
  exact fun h => (Finset.mem_sdiff.mp (hg' ⟨x,hx⟩)).2 (mem_zone.mpr (Or.inr h))

end Papers.Shared.DenseMatching
