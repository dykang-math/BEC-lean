module

public import Papers.Paper01.BlockPairStatistic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] (L : Layout P X J)

/-- A coordinate (p,y) denotes the entry in row y, column π(p). -/
def inArray (π : P ≃ V) (x : X) (v : V) : Prop :=
  x ∈ rowsAt L (L.slot (π.symm v))

theorem inArray_iff (π : P ≃ V) (x : X) (v : V) :
    inArray L π x v ↔ ∃ j, x ∈ rowsAt L j ∧ v ∈ colsAt L π j := by
  constructor
  · exact fun h => ⟨_, h, Finset.mem_image.mpr ⟨π.symm v, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,rfl⟩, π.apply_symm_apply v⟩⟩
  · rintro ⟨j,hx,hv⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    rw [inArray, Equiv.symm_apply_apply, (Finset.mem_filter.mp hp).2]
    exact hx

def entryWeight (p : P) : ℝ := 1 / (size L (L.slot p) : ℝ)

def entryMass (A : Finset (P × X)) : ℝ := ∑ i ∈ A, entryWeight L i.1

variable [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] (F : SimpleGraph V)
  (π : P ≃ V) (x : X) (v : V)

/-- All incompatible entries, with no test for forbidden assignments. -/
def incompatible : Finset (P × X) :=
  Finset.univ.filter fun i => i.2 ∈ part L (G.neighborFinset x) (L.slot i.1) ∧ F.Adj v (π i.1)

theorem mem_incompatible (p : P) (y : X) :
    (p,y) ∈ incompatible L G F π x v ↔
      inArray L π y (π p) ∧ G.Adj x y ∧ F.Adj v (π p) := by
  simp only [incompatible, Finset.mem_filter, Finset.mem_univ, true_and, part_eq,
    Finset.mem_inter, G.mem_neighborFinset, inArray, Equiv.symm_apply_apply]
  tauto

def gain : ℝ :=
  let I := incompatible L G F π x v
  ∑ i ∈ I, entryWeight L i.1 * entryMass L (I ∩ incompatible L G F π i.2 (π i.1))

theorem sum_incompatible (g : P × X → ℝ) :
    (∑ i ∈ incompatible L G F π x v, g i) =
    ∑ p, ∑ y ∈ part L (G.neighborFinset x) (L.slot p), g (p,y) * flag (F.Adj v (π p)) := by
  rw [incompatible, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [part_eq, ← Finset.univ_inter (G.neighborFinset x ∩ rowsAt L (L.slot p)),
    ← Finset.sum_ite_mem]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : F.Adj v (π p) <;> simp [h, flag, part_eq]

theorem intersection_mass (p : P) (y : X) :
    entryMass L (incompatible L G F π x v ∩ incompatible L G F π y (π p)) =
    ∑ r, ∑ z ∈ part L (G.neighborFinset x) (L.slot r),
      (entryWeight L r * flag (G.Adj y z ∧ F.Adj (π p) (π r))) * flag (F.Adj v (π r)) := by
  let I := incompatible L G F π x v
  let U := incompatible L G F π y (π p)
  have he : I ∩ U = I.filter (fun i => i ∈ U) := by ext; simp
  rw [entryMass, he, Finset.sum_filter]
  refine Eq.trans ?_ (sum_incompatible L G F π x v
    (fun i => entryWeight L i.1 * flag (G.Adj y i.2 ∧ F.Adj (π p) (π i.1))))
  apply Finset.sum_congr rfl
  rintro ⟨r,z⟩ hz
  have hz' := ((mem_incompatible L G F π x v r z).mp hz).1
  simp [U, mem_incompatible, hz', flag]

theorem flag_and (A B : Prop) : flag (A ∧ B) = flag A * flag B := by
  by_cases ha : A <;> simp [flag, ha]

theorem slot_pair_gain (p r : P) :
    (∑ y ∈ part L (G.neighborFinset x) (L.slot p),
      ∑ z ∈ part L (G.neighborFinset x) (L.slot r),
        entryWeight L p * (entryWeight L r * flag (G.Adj y z ∧ F.Adj (π p) (π r)) *
          flag (F.Adj v (π r))) * flag (F.Adj v (π p))) =
      pairTerm (kernel G L x) (around F v) (p,r) π := by
  unfold entryWeight pairTerm kernel around
  simp only [edgePairs_sum, flag_and, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The auxiliary statistic is defined for all draws, even before checking entry membership. -/
theorem gain_eq_pairStat :
    gain L G F π x v = pairStat (kernel G L x) (around F v) π := by
  unfold gain pairStat total
  rw [sum_incompatible, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  simp only [intersection_mass, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => slot_pair_gain L G F π x v p r

end Papers.Paper01.Blocks
