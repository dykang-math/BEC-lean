module

public import Papers.Paper01.Bijections.RequirementCosts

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

variable {r : Fill A B C} {c : Fill B A (Function.swap C)}

def Compliant (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (r : Fill A B C) :=
  ∀ i p x, Placed r i p x → ∀ j, requiresAt F ε B p j → ¬ sees G (A.batch j) x

omit [Fintype I] in
theorem allowed.comply (h : allowed G ε r)
    (hv : ∀ i p x, Placed r i p x → ¬ violation G F ε A B i p x) :
    Compliant G F ε r := by
  intro i p x hp j hj he
  by_cases hm : Marked G ε A i p
  · cases p with
    | inl l =>
      change l = j at hj
      subst l
      have hx := h i (.inl j) x hp
      rw [at_marked hm] at hx
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hp.inValue,he⟩)
    | inr y => exact (show False from hm).elim
  exact hv i p x hp ⟨hm,j,hj,he⟩

omit [Fintype I] [Fintype V] in
theorem Compliant.cell (h : Compliant G F ε r) (hp : Placed r i (.inl j) x)
    (hy : y ∈ A.batch j) : ¬ G.Adj x y :=
  fun he => h i _ x hp j (show j = j from rfl) ⟨y,hy,he⟩

omit [Fintype I] [Fintype V] in
theorem Compliant.other (h : Compliant G F ε r) (hp : Placed r i (.inr u) x)
    (hy : y ∈ A.batch j) (ha : G.Adj x y) :
    into F u (B.part j) ≤ ε*width F :=
  le_of_not_gt fun hv => h i _ x hp j hv ⟨y,hy,ha⟩

/-- If the assignments use the same row and the second has a fixed
column endpoint, no edge is possible on the column side. -/
theorem Compliant.shared (h : Compliant F G ε c) (hd : Shape F ε B)
    (hp : Placed r i p x) (ht : Placed r i (.inr v) y)
    (hu : (∃ j, p = .inl j ∧ Placed c j (.inl i) u) ∨ p = .inr u) : ¬ F.Adj u v := by
  rcases hu with ⟨j,_,hj⟩ | rfl
  · exact h.cell hj ht.batch
  exact fun ha => hd.free i hp.batch ht.batch ha.ne ha

end Papers.Paper01.Table
