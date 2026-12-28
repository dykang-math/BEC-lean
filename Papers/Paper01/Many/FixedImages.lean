module

public import Papers.Paper01.Many.RowChecks
public import Papers.Paper01.Bijections.TargetCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts

open Table Papers.Shared.PermutationStats
variable {V W : Type*} {X : Finset V} {Y : Finset W} {φ : ↥X ≃ ↥Y}

def fixedImage (φ : ↥X ≃ ↥Y) (S : Finset V) :=
  (traceSet X S).image fun x => (φ x).val

theorem mem_fixedImage {S : Finset V} {y : W} :
    y ∈ fixedImage φ S ↔ ∃ x : ↥X, x.val ∈ S ∧ (φ x).val = y := by
  simp only [fixedImage,Finset.mem_image,mem_traceSet]

theorem fixedImage_card [DecidableEq V] (φ : ↥X ≃ ↥Y) (S : Finset V) :
    (fixedImage φ S).card = (S ∩ X).card := by
  have hi : Function.Injective (fun x => (φ x).val) :=
    Subtype.val_injective.comp φ.injective
  rw [fixedImage,Finset.card_image_of_injective _ hi,trace_card]

theorem hits_arcs [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj]
    {R : V → W → Prop} {x : V} {B A : Finset W}
    (h : ∀ y ∈ B, R x y → ∃ z ∈ A, F.Adj z y) :
    hits R x B ≤ arcs F A B := by
  rw [arcs_symm]
  apply Finset.sum_le_sum
  intro y hy
  by_cases hh : R x y
  · obtain ⟨z,hz,he⟩ := h y hy hh
    rw [flag,ite_eq_left hh,into]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset ..).mpr he.symm,hz⟩⟩)
  rw [flag,ite_eq_right hh]
  exact into_nonneg ..

variable [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : SimpleGraph W} [DecidableRel F.Adj]

theorem blocked_hits (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (φ : ↥X ≃ ↥Y) (x : V) (B : Finset W) :
    hits (blocked G F φ) x B ≤ arcs F (fixedImage φ (G.neighborFinset x)) B := by
  apply hits_arcs
  rintro y _ ⟨a,ha,hb⟩
  exact ⟨_,mem_fixedImage.mpr ⟨a,(SimpleGraph.mem_neighborFinset ..).mpr ha.symm,rfl⟩,hb⟩

theorem blocked_hits_rev (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (φ : ↥X ≃ ↥Y) (y : W) (A : Finset V) :
    hits (Function.swap (blocked G F φ)) y A ≤
      arcs G (fixedImage φ.symm (F.neighborFinset y)) A := by
  apply hits_arcs
  rintro x _ ⟨a,ha,hb⟩
  exact ⟨_,mem_fixedImage.mpr ⟨φ a,(SimpleGraph.mem_neighborFinset ..).mpr hb.symm,
    by rw [Equiv.symm_apply_apply]⟩,ha⟩

def fixedWeight (F : SimpleGraph W) [DecidableRel F.Adj]
    (φ : ↥X ≃ ↥Y) (B : Finset W) (x : V) :=
  if h : x ∈ X then into F (φ ⟨x,h⟩).val B else 0

omit [Fintype V] in
theorem fixedWeight_nonneg (F : SimpleGraph W) [DecidableRel F.Adj]
    (φ : ↥X ≃ ↥Y) (B : Finset W) (x : V) : 0 ≤ fixedWeight F φ B x := by
  rw [fixedWeight]
  split
  · exact into_nonneg ..
  exact le_rfl

omit [Fintype V] in
theorem weight_sum (F : SimpleGraph W) [DecidableRel F.Adj]
    (φ : ↥X ≃ ↥Y) (B : Finset W) (S : Finset V) :
    ∑ x ∈ S, fixedWeight F φ B x = arcs F (fixedImage φ S) B := by
  have hi : Function.Injective (fun x => (φ x).val) := Subtype.val_injective.comp φ.injective
  rw [arcs,fixedImage,Finset.sum_image hi.injOn]
  have he : ∑ x ∈ S ∩ X, fixedWeight F φ B x = ∑ x ∈ S, fixedWeight F φ B x := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact dite_eq_right (fun h => hn (Finset.mem_inter.mpr ⟨hx,h⟩))
  rw [← he]
  symm
  apply Finset.sum_bij (fun x _ => x.val)
  · exact fun x hx => Finset.mem_inter.mpr ⟨mem_traceSet.mp hx,x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun x hx => ⟨⟨x,(Finset.mem_inter.mp hx).2⟩,mem_traceSet.mpr
      (Finset.mem_inter.mp hx).1,rfl⟩
  intro x _
  rw [fixedWeight,dite_eq_left x.property]

end Papers.Paper01.Many
