module

public import Papers.Paper01.Blocks.Ready
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

universe u

variable {P J : Type*} {X V : Type u} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

variable [Fintype J]

theorem Ready.candidates (h : Ready D σ π G F R T E d o s ζ ζ' B B')
    (Z : Finset V ⊕ X) :
    ((Blocks.candidates (D.layout σ) π F Z).card : ℝ) ≤ s^3 := by
  cases Z with
  | inl Z =>
    rw [Blocks.candidates,Finset.card_singleton,Nat.cast_one]
    exact one_le_pow₀ (by linarith only [scale_two h.large])
  | inr z =>
    rw [Blocks.candidates]
    apply (Nat.cast_le.mpr Finset.card_image_le).trans
    rw [cols_card]
    exact (h.room _).2

omit [Fintype J] in
theorem occurrences_sub (L : Layout P X J) (π : P ≃ V) (F : SimpleGraph V)
    [DecidableRel F.Adj] (T : Finset (GraphTest X V)) (e : P × X) :
    occurrences (graphTests L π F T) e ⊆ graphTests L π F (incident T e.2) := by
  intro U hU
  unfold occurrences at hU
  obtain ⟨hu,hm⟩ := Finset.mem_filter.mp hU
  obtain ⟨t,ht,Z,hz,rfl⟩ := mem_graphTests.mp hu
  have hx := ((rectangle_iff L π t.1 Z e).mp hm).2.1
  apply mem_graphTests.mpr
  exact ⟨t,Finset.mem_filter.mpr ⟨ht,Or.inl hx⟩,Z,hz,rfl⟩

omit [Fintype J] in
theorem graphTests_count (L : Layout P X J) (π : P ≃ V) (F : SimpleGraph V)
    [DecidableRel F.Adj] (T : Finset (GraphTest X V))
    (hb : ∀ Z, ((candidates L π F Z).card : ℝ) ≤ s^3) :
    ((graphTests L π F T).card : ℝ) ≤ T.card * s^3 := by
  unfold graphTests
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ T, s^3 := Finset.sum_le_sum fun t _ =>
      (Nat.cast_le.mpr Finset.card_image_le).trans (hb t.2)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem Ready.a1 (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    A1 (D.layout σ) (graphTests (D.layout σ) π F T) 3 (o+3) s q := by
  refine ⟨h.room,?_⟩
  intro e _
  have hs := (Real.exp_pos _).trans_le h.large
  have hi : ((incident T e.2).card : ℝ) ≤ s^o := h.z3.2 e.2
  have hu := Finset.card_le_card (occurrences_sub (D.layout σ) π F T e)
  rw [pow_add s o 3]
  exact (Nat.cast_le.mpr hu).trans ((graphTests_count (D.layout σ) π F
    (incident T e.2) h.candidates).trans (mul_le_mul_of_nonneg_right hi (pow_nonneg hs.le 3)))

end Papers.Paper01.Blocks
