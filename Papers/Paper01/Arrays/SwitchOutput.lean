module

public import Papers.Paper01.Arrays.Switch

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}


variable {g₀ : ↥H → Switch P X}

def replacements {H : Finset (P × X)} (g₀ : ↥H → Switch P X) :=
  Finset.univ.biUnion fun i => added i.val (g₀ i)

def withdrawn {H : Finset (P × X)} (g₀ : ↥H → Switch P X) :=
  Finset.univ.biUnion fun i => removed (g₀ i)

def switched (M : Finset (P × X)) {H : Finset (P × X)} (g₀ : ↥H → Switch P X) :=
  (M \ withdrawn g₀) ∪ replacements g₀

structure Ready (A : Problem L) (M : Finset (P × X)) {H : Finset (P × X)}
    (g₀ : ↥H → Switch P X) : Prop where
  fills : Fills L M H
  choices : ∀ i, Admissible A M (L.slot i.val.1) i.val (g₀ i)
  sound : ∀ i, Sound A i.val (g₀ i)
  separate : ∀ i k, i ≠ k → ¬ Conflict A i.val k.val (g₀ i) (g₀ k)

theorem Ready.removed_le (h : Ready A M g₀) : withdrawn g₀ ⊆ M := by
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_inter.mp ((h.choices i).old hi)).1

theorem Ready.added_le (h : Ready A M g₀) : replacements g₀ ⊆ A.available M := by
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  have hi' := entry_square L (h.fills.valid i.property)
  exact (Finset.mem_inter.mp ((h.choices i).new hi' hi)).1

theorem Ready.feasible (h : Ready A M g₀) (hv : A.feasible M) :
    A.feasible (switched M g₀) := by
  have hal : switched M g₀ ⊆ A.available M :=
    Finset.union_subset (Finset.sdiff_subset.trans hv) h.added_le
  intro i hi
  obtain ⟨hb,hf,hinc⟩ := (mem_available A M i).mp (hal hi)
  refine (mem_available _ _ _).mpr ⟨hb,hf,?_⟩
  intro e he hconf
  have hin := (mem_available A M e).mp (hal he)
  rcases Finset.mem_union.mp he with he|he
  · exact hinc _ (Finset.mem_sdiff.mp he).1 hconf
  rcases Finset.mem_union.mp hi with hi|hi
  · exact hin.2.2 _ (Finset.mem_sdiff.mp hi).1 (A.symm hconf)
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp he
  have hh : Clash A (added r.val (g₀ r)) (added k.val (g₀ k)) :=
    ⟨i,hr,e,Finset.mem_inter.mpr ⟨hconf,hk⟩⟩
  by_cases hd : r = k
  · subst k
    exact (h.sound r).2 hh
  exact h.separate r k hd (.inr hh)

theorem Ready.withdrawn_card (h : Ready A M g₀) : (withdrawn g₀).card = H.card * 3 := by
  have hp : (↑(Finset.univ : Finset ↥H) : Set ↥H).PairwiseDisjoint (fun i => removed (g₀ i)) := by
    intro i _ k _ hik
    exact Finset.disjoint_left.mpr fun e he he' =>
      h.separate i k hik (.inl ⟨e,Finset.mem_inter.mpr ⟨he,he'⟩⟩)
  rw [withdrawn,Finset.card_biUnion hp]
  rw [Finset.sum_congr rfl (g := fun _ => 3) (fun i _ => (h.sound i).1)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]

theorem Ready.switched_card (h : Ready A M g₀) (hm : matching L M) (hv : M ⊆ entries L) :
    (switched M g₀).card ≤ Fintype.card P := by
  have hr : (replacements g₀).card ≤ H.card * 4 := by
    apply le_trans (Finset.card_biUnion_le_card_mul _ _ 4 (fun _ _ => added_card _ _))
    simp
  have hu := h.fills.card_le hm hv
  have hs := Finset.card_le_card h.removed_le
  unfold switched
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_sdiff_of_subset h.removed_le,h.withdrawn_card]
  rw [h.withdrawn_card] at hs
  omega

/- A switch preserves the support of the old entries together with the anchor,
after projection on either coordinate. -/
omit [Fintype P] in
theorem switched_covers {α : Type*} (π : P × X → α)
    (hs : ∀ e u, (added e u).image π = (insert e (removed u)).image π)
    (g₀ : ↥H → Switch P X) : (M ∪ H).image π ⊆ (switched M g₀).image π := by
  have hh (i : ↥H) : (insert i.val (removed (g₀ i))).image π ⊆
      (switched M g₀).image π := by
    rw [← hs]
    apply Finset.image_mono
    exact fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
      Finset.mem_univ _,hy⟩)
  intro x hx
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp he with he|he
  · by_cases hw : e ∈ withdrawn g₀
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hw
      exact hh i (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi))
    exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hw⟩))
  exact hh ⟨e,he⟩ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))

end Papers.Paper01.Arrays
