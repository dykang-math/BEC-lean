module

public import Papers.Shared.Probability.BoxAvoidance
public import Papers.Shared.Probability.MeanExposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical
open Papers.Shared.Listed

variable {V : Type*} [Fintype V]
  {Z : Finset (Finset V)} {E : Finset V → Set (Equiv.Perm V)} {d b r : ℝ}

/-- A forbidden event for each finite support, with one observation allowed. -/
structure RareOn (Z : Finset (Finset V)) (E : Finset V → Set (Equiv.Perm V))
    (d b r : ℝ) : Prop where
  size : ∀ A ∈ Z, (A.card:ℝ) ≤ d
  frequency : ∀ v, ((Z.filter fun A => v ∈ A).card:ℝ) ≤ b
  localize : ∀ A ∈ Z, ∀ σ ∈ E A, ∀ τ ∈ prescription A σ, τ ∈ E A
  prob : ∀ A ∈ Z, ∀ (T : Finset V) (τ : Equiv.Perm V), T.card ≤ 1 →
    (given (prescription T τ)).real (E A) ≤ r

def cylinders (A : Finset V) (E : Finset V → Set (Equiv.Perm V)) :=
  (Finset.univ.filter (fun z : PairDraw V V V => z.2 ∈ E A)).image (box A)

abbrev Cylinder (Z : Finset (Finset V)) (E : Finset V → Set (Equiv.Perm V)) :=
  Σ A : ↥Z, ↥(cylinders A.val E)

theorem Cylinder.witness (i : Cylinder Z E) :
    ∃ w : PairDraw V V V, w.2 ∈ E i.1.val ∧ box i.1.val w = i.2.val := by
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp i.2.property
  exact ⟨z,(Finset.mem_filter.mp hz).2,he⟩

def Cylinder.draw (i : Cylinder Z E) := Classical.choose i.witness

theorem Cylinder.chosen (i : Cylinder Z E) :
    i.draw.2 ∈ E i.1.val ∧ box i.1.val i.draw = i.2.val := Classical.choose_spec i.witness

theorem Cylinder.replay (i : Cylinder Z E) {w : PairDraw V V V}
    (hw : w ∈ box i.1.val i.draw) : box i.1.val w = i.2.val := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hw
  rw [← i.chosen.2,box,box,prescription_eq h₁,prescription_eq h₂]

theorem RareOn.pointwise (h : RareOn Z E d b r) (p : V) (w : PairDraw V V V) :
    ∑ i : Cylinder Z E, flag (w ∈ box i.1.val i.draw ∧ p ∈ i.1.val) ≤
      ∑ A ∈ Z.filter (fun A => p ∈ A), flag (w.2 ∈ E A) := by
  rw [Fintype.sum_sigma,Finset.sum_filter,← Finset.sum_coe_sort Z]
  apply Finset.sum_le_sum
  intro A _
  by_cases hm : box A.val w ∈ cylinders A.val E
  · let B : ↥(cylinders A.val E) := ⟨_,hm⟩
    rw [Fintype.sum_eq_single B]
    · let i : Cylinder Z E := ⟨A,B⟩
      change flag (w ∈ box A.val i.draw ∧ p ∈ A.val) ≤
        if p ∈ A.val then flag (w.2 ∈ E A.val) else 0
      have hw : w ∈ box A.val i.draw := by
        change w ∈ box i.1.val i.draw
        rw [i.chosen.2]
        exact mem_box.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      have he : w.2 ∈ E A.val :=
        h.localize A.val A.property _ i.chosen.1 _ (Finset.mem_product.mp hw).2
      simp [flag,hw,he]
    · intro C hc
      let i : Cylinder Z E := ⟨A,C⟩
      exact ite_eq_right fun hw => hc (Subtype.ext (i.replay hw.1).symm)
  · apply le_trans (le_of_eq (Finset.sum_eq_zero ?_))
    · split
      · exact flag_nonneg _
      · exact le_rfl
    intro C _
    let i : Cylinder Z E := ⟨A,C⟩
    have hn : w ∉ box i.1.val i.draw := by
      intro hw
      have he : box A.val w = C.val := i.replay hw
      exact hm (he.symm ▸ C.property)
    exact ite_eq_right fun hw => hn hw.1

end Papers.Shared.PermutationStats
