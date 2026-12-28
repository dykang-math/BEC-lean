module

public import Papers.Paper01.Bijections.EndpointCover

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

/-- All ways a certificate can charge the specified row observation.
There is no choice of forcing order in these descriptions. -/
def missing (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (x : V) (D : Finset (Tag V W I J)) : Prop :=
  violation G F ε A B i p x ∧ D = {.inl (i,p,x)}

def previous (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (i : I) (p : J ⊕ W) (x : V) (D : Finset (Tag V W I J)) : Prop :=
  ∃ u ∈ targets F ε B i p, blocked G F φ x u ∧ D = rowTrace i p x u

def paired (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (i : I) (p : J ⊕ W) (x : V) (D : Finset (Tag V W I J)) : Prop :=
  ∃ k, ∃ t ∈ Slots B C k, together i p k t ∧
    ∃ y ∈ choices G ε A k t, G.Adj x y ∧
    ∃ u ∈ targets F ε B i p, ∃ v ∈ targets F ε B k t, F.Adj u v ∧
    D = rowTrace i p x u ∪ rowTrace k t y v

def mixed (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (i : I) (p : J ⊕ W) (x : V) (D : Finset (Tag V W I J)) : Prop :=
  ∃ l, ∃ y ∈ mixSet G ε A i p l, G.Adj x y ∧
    ∃ u ∈ targets F ε B i p, ∃ v ∈ B.values l, F.Adj u v ∧
    D = rowTrace i p x u ∪ {.inr (l,.inr y,v)}

def payable (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop)
    (i : I) (p : J ⊕ W) (x : V) (D : Finset (Tag V W I J)) : Prop :=
  (missing G F ε A B i p x D ∨ previous G F ε A B φ i p x D) ∨
  (paired G F ε A B C i p x D ∨ mixed G F ε A B i p x D)

theorem cover_missing (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i) (p) (x) :
    MassBound (ticket (charge G F ε A B)) (missing G F ε A B i p x)
      (reqCost G F ε A B i p x) := by
  unfold reqCost missing
  apply by_flag
  intro _
  apply MassBound.single (fun _ h => h) (fee_nonneg ..)
  rintro _ rfl
  rw [ticket, Finset.prod_singleton,charge]

theorem cover_previous (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (i) (p) (x) :
    MassBound (ticket (charge G F ε A B)) (previous G F ε A B φ i p x)
      (oldCost G F ε A B (blocked G F φ) i p x) := by
  unfold previous
  rw [oldCost,← mul_assoc,hits,Finset.mul_sum]
  apply by_members (ticket_nonneg (charge_nonneg G F ε A B))
  intro u _
  apply by_flag
  intro _
  apply MassBound.single (fun _ h => h) (mul_nonneg (fee_nonneg ..) (price_nonneg ..))
  rintro _ rfl
  exact (ticket_trace ..).le

theorem cover_paired (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop)
    (i) (p) (x) :
    MassBound (ticket (charge G F ε A B)) (paired G F ε A B C i p x)
      (rowCost G F ε A B C i p x) := by
  have hn := ticket_nonneg (charge_nonneg G F ε A B)
  unfold rowCost paired
  apply by_index hn
  intro k
  apply by_members hn
  intro t _
  by_cases ht : together i p k t
  · simp only [ht,true_and]
    apply by_neighbor hn
    intro y _ hxy
    rw [toll,opposite,ite_eq_left ht,← mul_assoc]
    apply by_edge hn (mul_nonneg (fee_nonneg ..) (fee_nonneg ..))
    intro u _ v _ huv
    rw [ticket_pair G F ε A B hxy huv]
    change _ ≤ _ * (price F ε B i p * price F ε B k t)
    exact (mul_mul_mul_comm _ _ _ _).le
  rw [toll,opposite,ite_eq_right ht,mul_zero,mul_zero,zero_mul]
  exact MassBound.none (fun _ hh => ht hh.1) le_rfl

theorem cover_mixed (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (i) (p) (x) :
    MassBound (ticket (charge G F ε A B)) (mixed G F ε A B i p x)
      (mixCost G F ε A B i p x) := by
  have hn := ticket_nonneg (charge_nonneg G F ε A B)
  unfold mixCost mixed
  apply by_index hn
  intro l
  rw [mul_comm (into ..),← mul_assoc]
  apply by_neighbor hn
  intro y _ _
  apply by_edge hn (fee_nonneg ..)
  intro u _ v _ _
  rw [ticket_mixed,mul_assoc]
  exact le_rfl

theorem cover_payable (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop) (i) (p) (x) :
    MassBound (ticket (charge G F ε A B)) (payable G F ε A B φ C i p x)
      (totalCost G F ε A B φ C i p x) :=
  ((cover_missing G F ε A B i p x).union (cover_previous G F ε A B φ i p x)).union
    ((cover_paired G F ε A B C i p x).union (cover_mixed G F ε A B i p x))

end Papers.Paper01.Table
