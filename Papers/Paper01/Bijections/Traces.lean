module

public import Papers.Paper01.Bijections.Incidence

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

/-- Record of an assignment using a row position. A cell has a second
observation in the column. -/
def rowTrace (i : I) (p : J ⊕ W) (x : V) (u : W) : Finset (Tag V W I J) :=
  match p with
  | .inl j => {.inl (i,.inl j,x),.inr (j,.inl i,u)}
  | .inr w => {.inl (i,.inr w,x)}

/-- Reverse the component tags without changing the recorded values. -/
def reverseTags (D : Finset (Tag V W I J)) : Finset (Tag W V J I) := D.image Sum.swap

omit [Fintype V] [Fintype W] [Fintype I] [Fintype J] in
theorem reverse_twice (D : Finset (Tag V W I J)) : reverseTags (reverseTags D) = D := by
  simp [reverseTags,Finset.image_image,Function.comp_def]

omit [Fintype V] [Fintype W] [Fintype I] [Fintype J] in
theorem reverse_injective :
    Function.Injective (reverseTags (V := V) (W := W) (I := I) (J := J)) :=
  Function.LeftInverse.injective reverse_twice

theorem reverse_ticket (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (D : Finset (Tag V W I J)) :
    ticket (charge G F ε A B) D = ticket (charge F G ε B A) (reverseTags D) := by
  have hi : Function.Injective (Sum.swap : Tag V W I J → Tag W V J I) :=
    Function.LeftInverse.injective Sum.swap_swap
  rw [ticket,ticket,reverseTags,Finset.prod_image hi.injOn]
  refine Finset.prod_congr rfl fun d _ => ?_
  rcases d with ⟨i,p,x⟩|⟨j,t,y⟩ <;> rfl

theorem ticket_trace (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i) (p) (x) (u) :
    ticket (charge G F ε A B) (rowTrace i p x u) =
    fee G ε A i p * price F ε B i p := by
  cases p with
  | inl j =>
    rw [rowTrace,ticket,Finset.prod_insert (by simp),Finset.prod_singleton,
      price_eq F ε B i j V]
    rfl
  | inr y => simp [rowTrace,ticket,charge,price,targets]

omit [Fintype V] [Fintype W] [Fintype I] [Fintype J] in
theorem disjoint_traces (hx : x ≠ y) (hu : u ≠ v) (i k : I) (p t : J ⊕ W) :
    Disjoint (rowTrace i p x u) (rowTrace k t y v) := by
  cases p <;> cases t <;>
    simp [rowTrace,hx,hx.symm,hu.symm]

theorem ticket_pair (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (hx : G.Adj x y) (hu : F.Adj u v) (i k : I) (p t : J ⊕ W) :
    ticket (charge G F ε A B) (rowTrace i p x u ∪ rowTrace k t y v) =
    fee G ε A i p * price F ε B i p * (fee G ε A k t * price F ε B k t) := by
  rw [ticket,Finset.prod_union (disjoint_traces hx.ne hu.ne ..),← ticket,← ticket,
    ticket_trace,ticket_trace]

theorem ticket_mixed (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (x : V) (u : W) (l : J) (y : V) (v : W) :
    ticket (charge G F ε A B) (rowTrace i p x u ∪ {.inr (l,.inr y,v)}) =
    fee G ε A i p * price F ε B i p * priceOf (B.values l) := by
  have hd : Disjoint (rowTrace i p x u) ({.inr (l,.inr y,v)} : Finset (Tag V W I J)) := by
    cases p <;> simp [rowTrace]
  rw [ticket,Finset.prod_union hd,Finset.prod_singleton,← ticket,ticket_trace,charge]
  simp only [fee,at_batch,priceOf]

end Papers.Paper01.Table
