module

public import Papers.Paper01.Bijections.Certificates

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}

open Papers.Shared.Listed

variable {φ : ↥A.fixed ≃ ↥B.fixed} {σ τ : Sampled G F ε A B C}
  {r : Fill A B C} {c : Fill B A (Function.swap C)}

variable {D E : Finset (Tag V W I J)}

/-- The observed row slot of a particular new assignment, including
the opposite column slot if the assignment comes from a cell. -/
def Link (r : Fill A B C) (c : Fill B A (Function.swap C)) (i : I) (p : J ⊕ W)
    (x : V) (u : W) :=
  Placed r i p x ∧ ((∃ j, p = .inl j ∧ Placed c j (.inl i) u) ∨ p = .inr u)

/-- An actual assignment, with all and only its observations recorded. -/
def Footprint (r : Fill A B C) (c : Fill B A (Function.swap C)) (x : V) (u : W)
    (D : Finset (Tag V W I J)) :=
  (∃ i j, Placed r i (.inl j) x ∧ Placed c j (.inl i) u ∧ D = rowTrace i (.inl j) x u) ∨
  (∃ i, Placed r i (.inr u) x ∧ D = {.inl (i,.inr u,x)}) ∨
  (∃ j, Placed c j (.inr x) u ∧ D = {.inr (j,.inr x,u)})

omit [Fintype V] [Fintype W] in
theorem New.footprint (h : New r c x u) : ∃ D, Footprint r c x u D := by
  rcases h with ⟨i,j,hi,hj⟩|⟨i,hi⟩|⟨j,hj⟩
  · exact ⟨_,.inl ⟨i,j,hi,hj,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨i,hi,rfl⟩)⟩
  exact ⟨_,.inr (.inr ⟨j,hj,rfl⟩)⟩

omit [Fintype V] [Fintype W] in
theorem Footprint.swap (h : Footprint r c x u D) : Footprint c r u x (reverseTags D) := by
  rcases h with ⟨i,j,hi,hj,rfl⟩|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
  · refine .inl ⟨j,i,hj,hi,?_⟩
    simp [rowTrace,reverseTags,Finset.pair_comm]
  · exact .inr (.inr ⟨i,hi,by simp [reverseTags]⟩)
  exact .inr (.inl ⟨j,hj,by simp [reverseTags]⟩)

omit [Fintype V] [Fintype W] in
theorem Footprint.size (h : Footprint r c x u D) : D.Nonempty ∧ D.card ≤ 2 := by
  rcases h with ⟨i,j,_,_,rfl⟩|⟨i,_,rfl⟩|⟨j,_,rfl⟩ <;> simp [rowTrace]

omit [Fintype V] [Fintype W] in
theorem Footprint.observed (h : Footprint r c x u D) : ∀ d ∈ D, Occurs r c d := by
  rcases h with ⟨i,j,hi,hj,rfl⟩|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩ <;>
    simp [rowTrace,Occurs]
  · exact ⟨hi,hj⟩
  · exact hi
  exact hj

omit [Fintype V] [Fintype W] in
theorem Footprint.left (h : Footprint r c x u D) (hd : .inl (i,p,y) ∈ D) :
    y = x ∧ Link r c i p x u ∧ D = rowTrace i p x u := by
  rcases h with ⟨k,j,hi,hj,rfl⟩|⟨k,hi,rfl⟩|⟨j,hj,rfl⟩ <;>
    simp [rowTrace] at hd
  · obtain ⟨rfl,rfl,rfl⟩ := hd
    exact ⟨rfl,⟨hi,.inl ⟨j,rfl,hj⟩⟩,rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := hd
  exact ⟨rfl,⟨hi,.inr rfl⟩,rfl⟩

omit [Fintype V] [Fintype W] in
theorem Footprint.cases_row (h : Footprint r c x u D) :
    (∃ i p, Link r c i p x u ∧ D = rowTrace i p x u) ∨
    (∃ j, Placed c j (.inr x) u ∧ D = {.inr (j,.inr x,u)}) := by
  rcases h with ⟨i,j,hi,hj,rfl⟩|⟨i,hi,rfl⟩|hh
  · exact .inl ⟨i,.inl j,⟨hi,.inl ⟨j,rfl,hj⟩⟩,rfl⟩
  · exact .inl ⟨i,.inr u,⟨hi,.inr rfl⟩,rfl⟩
  exact .inr hh

omit [Fintype V] in
theorem Link.target (h : Link r c i p x u) (ha : allowed F ε c) :
    u ∈ targets F ε B i p := by
  rcases h.2 with ⟨j,rfl,hj⟩|rfl
  · have hu := ha j _ _ hj
    by_cases hm : (markedSet F ε B j i).Nonempty <;>
      simpa [targets,choices,Marked,hm] using hu
  exact Finset.mem_singleton_self _

end Papers.Paper01.Table
