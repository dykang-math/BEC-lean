module

public import Papers.Paper01.RoundTail

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

def separated (D : Network I) (S : Finset I) :=
  (S ×ˢ S).filter fun e => e.2 ∉ D.near e.1

def excluded (D : Network I) (S : Finset I) (i k : I) :=
  (S ∪ D.near i ∪ D.near k) \ {i,k}

def alone (D : Network I) (S : Finset I) (x : I → Bool) (i k : I) :=
  x i = true ∧ x k = true ∧ ∀ j ∈ excluded D S i k, x j = false

theorem mem_separated :
    (i,k) ∈ separated D S ↔ i ∈ S ∧ k ∈ S ∧ k ∉ D.near i := by
  simp [separated,and_assoc]

theorem alone_wins (ht : k ∉ D.near i) (h : alone D S x i k) :
    wins D x i ∧ wins D x k := by
  refine ⟨⟨h.1,?_⟩,⟨h.2.1,?_⟩⟩
  · intro j hj
    have hn := earlier_sub D i hj
    have hne : j ≠ k := fun e => ht (e ▸ hn)
    exact h.2.2 j (by simp [excluded, hn, hne,(Finset.mem_filter.mp hj).2.ne])
  intro j hj
  have hn := earlier_sub D k hj
  have hne : j ≠ i := fun e => ht (D.symm (e ▸ hn))
  exact h.2.2 j (by simp [excluded, hn, hne,(Finset.mem_filter.mp hj).2.ne])

theorem alone_card (D : Network I) (S : Finset I) (x : I → Bool)
    (ha : alone D S x i k) :
    ((separated D S).filter fun e => alone D S x e.1 e.2).card ≤ 2 := by
  have pairs {j : I} (hj : j ∈ S) (hp : x j = true) : j = i ∨ j = k := by
    by_contra! hh
    have he := ha.2.2 j (by simp [excluded, hj,hh.1,hh.2])
    exact Bool.noConfusion (hp.symm.trans he)
  apply le_trans (b := ({(i,k),(k,i)} : Finset (I × I)).card)
  · apply Finset.card_le_card
    rintro ⟨u,v⟩ h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨hu,hv,hn⟩ := mem_separated.mp h₁
    rcases pairs hu h₂.1 with rfl|rfl <;>
      rcases pairs hv h₂.2.1 with rfl|rfl <;> simp_all [D.self]
  simpa using Finset.card_insert_le (i,k) ({(k,i)} : Finset (I × I))

end Papers.Paper01.Rounds
