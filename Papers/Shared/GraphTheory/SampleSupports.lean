module

public import Papers.Shared.Probability.SubsetTail
public import Papers.Shared.GraphTheory.EdgeCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical
open Papers.Shared.GraphCounts

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {A S : Finset V} {Z : Finset (Finset V)} {p d η : ℝ}

/-- Add the slices needed to estimate ordered edge counts using only linear tests. -/
def slices (A : Finset V) : Finset (Finset V) :=
  insert A (A.image (fun v => G.neighborFinset v ∩ A))

theorem slice_subset {B : Finset V} (hb : B ∈ slices G A) : B ⊆ A := by
  rcases Finset.mem_insert.mp hb with rfl|hb
  · exact Finset.Subset.refl _
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
  exact Finset.inter_subset_right

theorem slices_size (A : Finset V) : (slices G A).card ≤ A.card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)

theorem slices_frequency (hd : 1 ≤ d) (hz : ∀ A ∈ Z, (A.card:ℝ) ≤ d)
    (hf : ∀ x, ((Z.filter fun A => x ∈ A).card:ℝ) ≤ 3*d) (x : V) :
    (((Z.biUnion (slices G)).filter fun A => x ∈ A).card:ℝ) ≤ 6*d^2 := by
  let W := Z.filter fun A => x ∈ A
  have hs : (Z.biUnion (slices G)).filter (fun A => x ∈ A) ⊆ W.biUnion (slices G) := by
    intro B hb
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hb
    obtain ⟨A,ha,hb⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_biUnion.mpr
      ⟨A,Finset.mem_filter.mpr ⟨ha,slice_subset G hb hx⟩,hb⟩
  apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le))
  rw [Nat.cast_sum]
  have he (A) (ha : A ∈ W) : ((slices G A).card:ℝ) ≤ 2*d := by
    apply (Nat.cast_le.mpr (slices_size G A)).trans
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hd,hz A (Finset.mem_filter.mp ha).1]
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have ht : (W.card:ℝ) ≤ 3*d := hf x
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ d by linarith only [hd])]

theorem arcs_pick (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (ha : (A.card:ℝ) ≤ d)
    (hh : ∀ B ∈ slices G A, |((B ∩ S).card:ℝ) - p*B.card| ≤ 4*η*d) :
    arcs G (A ∩ S) (A ∩ S) ≤ p^2*arcs G A A+8*η*d^2 := by
  have he (x) (hx : x ∈ A) : into G x (A ∩ S) ≤ p*into G x A+4*η*d := by
    unfold into
    rw [← Finset.inter_assoc]
    have ht := (abs_le.mp (hh (G.neighborFinset x ∩ A)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))).2
    linarith only [ht]
  have step (U : Finset V) (hu : U ⊆ A) :
      arcs G U (A ∩ S) ≤ p*arcs G U A+4*η*d^2 := by
    apply (Finset.sum_le_sum (s := U) (fun x hx => he x (hu hx))).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,arcs]
    linarith only [mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card hu)).trans ha) (mul_nonneg hη hd)]
  have ht := step A (Finset.Subset.refl _)
  rw [arcs_symm] at ht
  linarith only [step (A ∩ S) Finset.inter_subset_left,
    mul_le_mul_of_nonneg_left ht hp.1,mul_le_mul_of_nonneg_right hp.2
      (mul_nonneg hη (sq_nonneg d))]

theorem SampleRange.graph_subset (h : SampleRange d η) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ A ∈ Z, (A.card:ℝ) ≤ d)
    (hf : ∀ x, ((Z.filter fun A => x ∈ A).card:ℝ) ≤ 3*d)
    {l : ℕ} (hm : l ≤ Fintype.card V) (hl : p*Fintype.card V ≤ (l:ℝ))
    (hu : (l:ℝ) ≤ p*Fintype.card V + 2) :
    ∃ S : Finset V, S.card = l ∧ ∀ A ∈ Z,
      |((A ∩ S).card:ℝ) - p*A.card| ≤ 4*η*d ∧
      arcs G (A ∩ S) (A ∩ S) ≤ p^2*arcs G A A+8*η*d^2 := by
  have hsize (B) (hb : B ∈ Z.biUnion (slices G)) : (B.card:ℝ) ≤ d := by
    obtain ⟨A,ha,hb⟩ := Finset.mem_biUnion.mp hb
    exact (Nat.cast_le.mpr (Finset.card_le_card (slice_subset G hb))).trans (hz A ha)
  obtain ⟨S,hs,hb⟩ := h.subset hp _ hsize (slices_frequency G h.large hz hf) hm hl hu
  refine ⟨S,hs,fun A ha => ?_⟩
  have he (B) (ht : B ∈ slices G A) := hb B (Finset.mem_biUnion.mpr ⟨A,ha,ht⟩)
  exact ⟨he _ (Finset.mem_insert_self ..),
    arcs_pick G hp (zero_le_one.trans h.large) h.pos.le (hz A ha) he⟩

/-- Transport through the decision procedure supplied by a concrete vertex type. -/
theorem SampleRange.graph_subset_decidable [de : DecidableEq V]
    (h : SampleRange d η) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ A ∈ Z, (A.card:ℝ) ≤ d)
    (hf : ∀ x, ((Z.filter fun A => x ∈ A).card:ℝ) ≤ 3*d)
    {l : ℕ} (hm : l ≤ Fintype.card V) (hl : p*Fintype.card V ≤ (l:ℝ))
    (hu : (l:ℝ) ≤ p*Fintype.card V + 2) :
    ∃ S : Finset V, S.card = l ∧ ∀ A ∈ Z,
      |((A ∩ S).card:ℝ) - p*A.card| ≤ 4*η*d ∧
      arcs G (A ∩ S) (A ∩ S) ≤ p^2*arcs G A A+8*η*d^2 := by
  have he : de = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst de
  exact h.graph_subset G hp hz hf hm hl hu

end Papers.Shared.PermutationStats
