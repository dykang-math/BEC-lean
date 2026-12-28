module

public import Papers.Paper01.Blocks.ExtraConflicts
public import Papers.Paper01.Arrays.ArrayWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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


omit [Fintype P] [Fintype X] [Fintype V] [Fintype J] in
theorem supplement_budget {m : ℝ} (hq : 0 < q) (hu : q ≤ 1/1024)
    (hm : (q^200)⁻¹ ≤ m) :
    ((q^10)⁻¹+1)*((q^10)⁻¹*(q^10)⁻¹) ≤ (q/8)*m := by
  have h₁ : q ≤ 1 := hu.trans (by norm_num)
  have hv := one_le_inv₀ (pow_pos hq 10) |>.mpr (pow_le_one₀ hq.le h₁)
  have hc : (q^32)⁻¹ ≤ m :=
    (inv_anti₀ (pow_pos hq _) (pow_le_pow_of_le_one hq.le h₁ (by decide : 32 ≤ 200))).trans hm
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity))
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl hv)
    (by positivity : 0 ≤ (q^10)⁻¹ * (q^10)⁻¹)).trans
  rw [← two_mul]
  field_simp
  linarith only [hu]

theorem Ready.supplement_mass (h : Ready D σ π G F R T E d o s ζ ζ' B B')
    (l : X ⊕ P) :
    entryMass (D.layout σ) (supplement (D.layout σ) π G F E ∩ line (D.layout σ) l) ≤ q/8 := by
  let j := lineIndex (D.layout σ) l
  apply (mass_mono _ (Finset.inter_subset_inter (Finset.Subset.refl _)
    (line_square (D.layout σ) l))).trans
  rw [mass_of_subset _ (j := j) Finset.inter_subset_right, div_le_iff₀ (size_pos _ _)]
  exact (h.supplement_count j).trans (supplement_budget h.pos h.small (D.bounds j).1)

attribute [local instance] entryOrder

omit [Fintype J] in
theorem banned_weight {z : ℝ} {l : X ⊕ P} (hq : 0 < q) (hu : q ≤ 1/1024)
    (hz : q ≤ z^5)
    (hh : entryMass L (banned L π R ∩ line L l) ≤ z^5/4 + 4*q^2)
    (he : entryMass L (supplement L π G F E ∩ line L l) ≤ q/8) :
    entryMass L ((graphProblem L π G F R E).forbidden ∩ line L l) ≤ z^5/2 := by
  change entryMass L ((banned L π R ∪ supplement L π G F E) ∩ line L l) ≤ _
  rw [Finset.union_inter_distrib_right]
  apply (Rounds.union_cost _ _ (fun i : P × X => (entryWeight_pos L i.1).le)).trans
  change entryMass L _ + entryMass L _ ≤ _
  linarith only [hh,he,hz,mul_le_mul_of_nonneg_left hu hq.le,hq]

end Papers.Paper01.Blocks
