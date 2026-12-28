module

public import Papers.Paper01.Bijections.ListSizes
public import Papers.Shared.Probability.IndependentLists

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

open Papers.Shared.Listed

def menu (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J)
    (B : Side W J I) (C : I → J → Prop) (i : I) (p : ↥(Slots B C i)) : Finset ↥(A.values i) :=
  Finset.univ.filter (fun x => x.val ∈ choices G ε A i p.val)

variable {z : ↥(Slots B C i)}

omit [Fintype I] [Fintype W] in
theorem mem_menu {x : ↥(A.values i)} :
    x ∈ menu G ε A B C i z ↔ x.val ∈ choices G ε A i z.val := by simp [menu]

omit [Fintype I] [Fintype W] in
theorem menu_card (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (B : Side W J I) (C : I → J → Prop) (i) (p : ↥(Slots B C i)) :
    (menu G ε A B C i p).card = (choices G ε A i p.val).card := by
  apply Finset.card_bij (fun x _ => x.val)
  · exact fun _ hx => mem_menu.mp hx
  · exact fun _ _ _ _ => Subtype.ext
  exact fun x hx => ⟨⟨x,choices_sub G ε A i p.val hx⟩,mem_menu.mpr hx,rfl⟩

omit [Fintype I] [Fintype W] in
theorem restricted_le_marks (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (A : Side V I J) (B : Side W J I) (C : I → J → Prop) (i) :
    (restricted (menu G ε A B C i)).card ≤ (markedColumns G ε A C i).card := by
  let f : ↥(Slots B C i) → J ⊕ W := Subtype.val
  rw [← Finset.card_image_of_injective _ (show Function.Injective f from Subtype.val_injective),
    ← Finset.card_image_of_injective (markedColumns G ε A C i) (Sum.inl_injective (β := W))]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
  have hm : Marked G ε A i z.val := by
    by_contra hn
    apply (mem_restricted z).mp hz
    ext x
    rw [mem_menu,unrestricted hn]
    exact iff_of_true x.property (Finset.mem_univ _)
  obtain ⟨j|y,hp⟩ := z
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mp hp,hm⟩,rfl⟩
  exact (show False from hm).elim

omit [Fintype I] in
theorem Lines.menu_loss (h : Lines G F ε T A B C) (he : Room ε T)
    (hw : Wide ε G) (i) (p : ↥(Slots B C i)) :
    2*((restricted (menu G ε A B C i)).card+4) ≤ (menu G ε A B C i p).card := by
  rw [menu_card]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (restricted_le_marks G ε A B C i) _)).trans
    (h.list_loss he hw p.property)

end Papers.Paper01.Table
