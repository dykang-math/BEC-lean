module

public import Papers.Shared.Combinatorics.HallReserve

@[expose] public section

noncomputable section

namespace Papers.Shared.Reserve

open scoped Classical
variable {V I : Type*} {L : V → Finset I} {A B X Y : Finset V} {t : ℕ} [Fintype I]

def choices (C : I → Finset V) (x : V) := Finset.univ.filter fun i => x ∈ C i

theorem mem_choices {C : I → Finset V} {x : V} {i : I} :
    i ∈ choices C x ↔ x ∈ C i := by simp [choices]

theorem of_candidates (C : I → Finset V) (ht : t ≤ Fintype.card I)
    (hc : ∀ i, Fintype.card I ≤ (C i).card)
    (hp : ∀ x y, t < (Finset.univ.filter fun i => x ∈ C i ∧ y ∈ C i).card) :
    ∃ X : Finset V, X.card = Fintype.card I - t ∧
      ∀ Y : Finset V, Y.card = t → Disjoint X Y →
        ∃ e : ↥(X ∪ Y) ≃ I, ∀ x : ↥(X ∪ Y), x.val ∈ C (e x) := by
  have ho : Overlap (choices C) t := by
    intro x y
    rw [show choices C x ∩ choices C y =
      Finset.univ.filter (fun i => x ∈ C i ∧ y ∈ C i) by ext; simp [mem_choices]]
    exact hp x y
  have hs (A : Finset V) (ha : A.card+t < Fintype.card I) (i : I) :
      ∃ x ∉ A, i ∈ choices C x := by
    have hl := hc i
    obtain ⟨x,hx,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : A.card < (C i).card)
    exact ⟨x,hn,mem_choices.mpr hx⟩
  obtain ⟨X,hx,h⟩ := reserve ht ho hs
  refine ⟨X,hx,?_⟩
  intro Y hy hd
  obtain ⟨e,he⟩ := h Y hy hd
  exact ⟨e,fun x => mem_choices.mp (he x)⟩

end Papers.Shared.Reserve
