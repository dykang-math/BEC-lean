module

public import Papers.Shared.Probability.EncodedAvoidance
public import Papers.Paper01.Bijections.TotalCost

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

/-- A position and value with the component and its orientation retained. -/
abbrev Tag (V W I J : Type) := (I × (J ⊕ W) × V) ⊕ (J × (I ⊕ V) × W)

def observe (σ : Sampled G F ε A B C) : Sigma (Pos A B C) → Tag V W I J
  | ⟨.inl i,p⟩ => .inl (i,p.val,(left σ i p).val)
  | ⟨.inr j,t⟩ => .inr (j,t.val,(right σ j t).val)

def charge (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) : Tag V W I J → ℝ
  | .inl (i,p,_) => fee G ε A i p
  | .inr (j,t,_) => fee F ε B j t

theorem charge_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (d) :
    0 ≤ charge G F ε A B d := by
  rcases d with ⟨i,p,x⟩ | ⟨j,t,y⟩ <;> exact fee_nonneg ..

theorem observe_inj (σ τ : Sampled G F ε A B C) (m n : Sigma (Pos A B C))
    (he : observe σ m = observe τ n) :
    m = n ∧ tagged τ m = tagged σ m := by
  rcases m with ⟨i|j,p⟩ <;> rcases n with ⟨k|l,t⟩ <;>
    simp only [observe,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at he
  · obtain ⟨rfl,hp,hy⟩ := he
    have eq : p = t := Subtype.ext hp
    subst t
    exact ⟨rfl,congrArg (Sigma.mk (β := Val A B) (.inl i))
      (show left τ i p = left σ i p from Subtype.ext hy.symm)⟩
  obtain ⟨rfl,hp,hy⟩ := he
  have eq : p = t := Subtype.ext hp
  subst t
  exact ⟨rfl,congrArg (Sigma.mk (β := Val A B) (.inr j))
    (show right τ j p = right σ j p from Subtype.ext hy.symm)⟩

theorem observation_encoding (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :
    Encoding (lists G F ε A B C) observe (charge G F ε A B) := by
  refine ⟨fun σ m n he => (observe_inj σ σ m n he).1,
    fun σ τ m n he => (observe_inj σ τ m n he).2,?_⟩
  rintro σ ⟨i|j,p⟩
  · change ↥(Slots B C i) at p
    change fee G ε A i p.val = 1 / ((menu G ε A B C i p).card:ℝ)
    rw [fee,menu_card]
  change ↥(Slots A (Function.swap C) j) at p
  change fee F ε B j p.val = 1 / ((menu F ε B A (Function.swap C) j p).card:ℝ)
  rw [fee,menu_card]

def Occurs (r : Fill A B C) (c : Fill B A (Function.swap C)) : Tag V W I J → Prop
  | .inl (i,p,x) => Placed r i p x
  | .inr (j,t,y) => Placed c j t y

theorem recorded_iff (σ : Sampled G F ε A B C) (D : Finset (Tag V W I J)) :
    Recorded observe σ D ↔ ∀ d ∈ D, Occurs (left σ) (right σ) d := by
  constructor
  · intro h d hd
    obtain ⟨⟨i|j,p⟩,rfl⟩ := h d hd <;> exact ⟨p.property,rfl⟩
  rintro h (⟨i,p,x⟩|⟨j,t,y⟩) hd
  · obtain ⟨hp,rfl⟩ := h _ hd
    exact ⟨⟨.inl i,⟨p,hp⟩⟩,rfl⟩
  obtain ⟨ht,rfl⟩ := h _ hd
  exact ⟨⟨.inr j,⟨t,ht⟩⟩,rfl⟩

end Papers.Paper01.Table
