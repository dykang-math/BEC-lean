module

public import Papers.Paper01.Bijections.Traces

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

/-- Cover a collection of events by their possible opposite endpoints. -/
theorem by_members {X Y : Type*} {f : X → ℝ} {s : Finset Y} {g : Y → ℝ}
    {Q : Y → X → Prop} (hf : ∀ d, 0 ≤ f d)
    (hq : ∀ y ∈ s, MassBound f (Q y) (g y)) :
    MassBound f (fun d => ∃ y ∈ s, Q y d) (∑ y ∈ s, g y) :=
  MassBound.cover hf (fun _ hd => hd) hq

theorem by_index {X Y : Type*} [Fintype Y] {f : X → ℝ} {g : Y → ℝ}
    {Q : Y → X → Prop} (hf : ∀ d, 0 ≤ f d)
    (hq : ∀ y, MassBound f (Q y) (g y)) :
    MassBound f (fun d => ∃ y, Q y d) (∑ y, g y) :=
  MassBound.cover (R := Q) hf (fun _ ⟨y,hy⟩ => ⟨y,Finset.mem_univ _,hy⟩)
    (fun y _ => hq y)

theorem by_flag {X : Type*} {f : X → ℝ} {R : Prop} {Q : X → Prop}
    (h : R → MassBound f Q α) :
    MassBound f (fun d => R ∧ Q d) (α * flag R) := by
  by_cases hr : R
  · rw [flag,ite_eq_left hr,mul_one]
    exact (h hr).sub fun _ hd => hd.2
  rw [flag,ite_eq_right hr,mul_zero]
  exact MassBound.none (fun _ hd => hr hd.1) le_rfl

theorem by_neighbor {X : Type*} {f : X → ℝ} {Q : V → X → Prop}
    (hf : ∀ d, 0 ≤ f d)
    (hq : ∀ y ∈ S, G.Adj x y → MassBound f (Q y) α) :
    MassBound f (fun d => ∃ y ∈ S, G.Adj x y ∧ Q y d) (α * into G x S) := by
  rw [into_sum,Finset.mul_sum]
  exact by_members (Q := fun y d => G.Adj x y ∧ Q y d) hf fun y hy => by_flag (hq y hy)

theorem by_edge {X : Type*} {f : X → ℝ} {d : V → V → X}
    (hf : ∀ o, 0 ≤ f o) (ha : 0 ≤ α)
    (hd : ∀ x ∈ S, ∀ y ∈ U, G.Adj x y →
      f (d x y) ≤ α * (priceOf S * priceOf U)) :
    MassBound f (fun o => ∃ x ∈ S, ∃ y ∈ U, G.Adj x y ∧ o = d x y)
      (α * edgeCost G S U) := by
  rw [edgeCost,← mul_assoc (priceOf S),← mul_assoc,arcs,Finset.mul_sum]
  apply by_members (Q := fun x o => ∃ y ∈ U, G.Adj x y ∧ o = d x y) hf
  intro x hx
  refine by_neighbor (Q := fun y o => o = d x y) hf fun y hy hxy => ?_
  exact MassBound.single (fun _ h => h)
    (mul_nonneg ha (mul_nonneg (priceOf_nonneg _) (priceOf_nonneg _)))
    (fun _ h => h.symm ▸ hd x hx y hy hxy)

end Papers.Paper01.Table
