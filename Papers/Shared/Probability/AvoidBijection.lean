module

public import Papers.Shared.Probability.IndependentDraw
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x v : V} {W S Z : Finset V} {m j h k : ℕ} {b : ℕ → ℝ} {r : ℝ}

/-- Hall on two copies of W. This does not require W to have even size. -/
theorem avoid_bijection (hc : ∀ x ∈ W, (zone G x).card + G.cliqueNum < W.card) :
    ∃ e : ↥W ≃ ↥W, ∀ x : ↥W, (e x).val ∉ zone G x.val := by
  let L : ↥W → Finset V := fun x => W \ zone G x.val
  have hall (A : Finset ↥W) : A.card ≤ (A.biUnion L).card := by
    let B := A.image Subtype.val
    let N := A.biUnion L
    have he : B.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hs : B ⊆ W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact i.property
    have hn {x} (hx : x ∈ B) : W \ zone G x ⊆ N := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.subset_biUnion_of_mem L hi
    have hm {x y} (hx : x ∈ B) (hy : y ∈ B \ N) : y ∈ zone G x := by
      obtain ⟨hy,ht⟩ := Finset.mem_sdiff.mp hy
      exact by_contra fun h => ht (hn hx (Finset.mem_sdiff.mpr ⟨hs hy,h⟩))
    have hq : G.IsClique ↑(B \ N) := by
      intro x hx y hy hne
      exact (mem_zone.mp (hm (Finset.mem_sdiff.mp hx).1 hy)).resolve_left (Ne.symm hne)
    rw [← he]
    rcases (B \ N).eq_empty_or_nonempty with hh|⟨x,hx⟩
    · exact Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hh)
    have hj : W \ zone G x ⊆ N \ B := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨hn (Finset.mem_sdiff.mp hx).1 hy,fun hyb =>
        (Finset.mem_sdiff.mp hy).2 (zone_comm.mp (hm hyb hx))⟩
    have ht := hc x (hs (Finset.mem_sdiff.mp hx).1)
    have ha := hq.card_le_cliqueNum
    have hb := Finset.card_le_card hj
    have hu := Finset.card_le_card_sdiff_add_card (s := W) (t := zone G x)
    have hp := Finset.card_sdiff_add_card N B
    rw [Finset.union_comm,← Finset.card_sdiff_add_card] at hp
    change B.card ≤ N.card
    omega
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let g := fun x : ↥W => (⟨f x,(Finset.mem_sdiff.mp (hm x)).1⟩ : ↥W)
  have hg : Function.Injective g := fun _ _ he => hf (congrArg Subtype.val he)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
    fun x => (Finset.mem_sdiff.mp (hm x)).2⟩

end Papers.Shared.Draws
