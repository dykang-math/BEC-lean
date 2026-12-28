module

public import Papers.Paper01.Coloring.FinishSeats
public import Papers.Paper01.Coloring.PairPalette
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.Reserve

variable {p r : ℕ} {S Z X₀ : Finset H} {D : Fin p → Finset H}

omit [Fintype H] [DecidableRel P.Adj] in
theorem BudgetedGroups.merge {A : Type*} [Fintype A] {E : A → Finset H}
    (he : BudgetedGroups s K P W w ℓ E) (hc : BudgetedGroups s K P S w ℓ Y')
    (hs : S ⊆ W) (hd : ∀ i j, Disjoint (E i) (Y' j)) :
    EqualParts s K P W w ℓ (Sum.elim E Y') := by
  refine ⟨⟨Sum.rec he.size hc.size,Sum.rec he.mem (fun j => (hc.mem j).trans hs),
    ?_,Sum.rec he.free hc.free⟩,Sum.rec he.checked hc.checked,fun x => ?_⟩
  · intro x i j hi hj
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (he.unique hi hj)
      | inr b => exact (Finset.disjoint_left.mp (hd a b) hi hj).elim
    | inr a =>
      cases j with
      | inl b => exact (Finset.disjoint_left.mp (hd b a) hj hi).elim
      | inr b => exact congrArg Sum.inr (hc.unique hi hj)
  have h₁ := he.bound x
  have h₂ := hc.bound x
  rw [Finset.card_filter,Fintype.sum_sum_type,Nat.cast_add,two_mul]
  rw [Finset.card_filter] at h₁ h₂
  exact add_le_add h₁ h₂

/-- The last matching is chosen only after the ordinary draws are known. -/
theorem Ground.fill (h : Ground s K P W w ℓ k R) (hu : R^16 ≤ s) (hl : 3 ≤ ℓ) :
    Filled s K P W w ℓ k := by
  obtain ⟨p,r,hq⟩ := h.toSizeData.quotas
  obtain ⟨D,X,hd,hS,hn⟩ := h.prepare hq hl
  obtain ⟨C,hc,hx,hy⟩ := h.full_draws hu hq hl hn
  have ht : 2 ≤ level s := by
    unfold level
    nlinarith only [h.log]
  obtain ⟨E,he,hd'⟩ := hd.restore hl ht hc hy
  refine ⟨Fin p ⊕ Fin (k-p),inferInstance,Sum.elim E C,?_,
    he.merge (hc.extend_budget ht hx hc.toGroups (fun i => by simp)) hS hd'⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hp := (hq.facts hl h.length).2.2.2.1
  omega

theorem Problem.small_colors (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β) :
    Solvable s G Γ n T B := by
  have hp := (hc.peak_data hs.toReady).1
  by_cases h₁ : peak L n = 1
  · exact h.peak_one hc hs.toRoom h₁
  by_cases h₂ : peak L n = 2
  · exact h.peak_two hc hs h₂
  obtain ⟨R,C,p,hu⟩ := h.slow_pool hc hs
  exact p.solve h hc hs.toReady (p.ground.fill hu (by omega))

end Papers.Paper01.Coloring
