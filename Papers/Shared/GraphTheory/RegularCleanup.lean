module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

open Finpartition
variable {W I : Type} [Fintype W] [Fintype I]
  {G : SimpleGraph W} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset W)}
  {A B S T : Finset W} {n k m c K L : ℕ} {ε η α p : ℝ}

def defects (P : Finpartition (Finset.univ : Finset W)) (G : SimpleGraph W)
    [DecidableRel G.Adj] (ε : ℝ) (A : Finset W) :=
  ((P.nonUniforms G ε).filter fun e => e.1 = A).card

def cleaned (P : Finpartition (Finset.univ : Finset W)) (G : SimpleGraph W)
    [DecidableRel G.Adj] (ε α : ℝ) :=
  P.parts.filter fun A => (defects P G ε A:ℝ) ≤ α*P.parts.card

theorem defects_sum (P : Finpartition (Finset.univ : Finset W)) (G : SimpleGraph W)
    [DecidableRel G.Adj] (ε : ℝ) :
    ∑ A ∈ P.parts, defects P G ε A = (P.nonUniforms G ε).card := by
  unfold defects
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ Prod.fst]
  congr 1
  exact Finset.filter_true_of_mem fun e he => (P.mk_mem_nonUniforms G |>.mp he).1

theorem removed_bound (hP : P.IsUniform G ε) (hp : 0 < P.parts.card)
    (hε : 0 < ε) (hα : 0 < α) (h : ε ≤ α^2) :
    ((P.parts \ cleaned P G ε α).card:ℝ) ≤ α*P.parts.card := by
  let U := P.parts \ cleaned P G ε α
  have hu (A) (ha : A ∈ U) : α*P.parts.card ≤ (defects P G ε A:ℝ) := by
    rcases Finset.mem_sdiff.mp ha with ⟨hm,hn⟩
    exact le_of_not_ge fun he => hn (Finset.mem_filter.mpr ⟨hm,he⟩)
  have hs := (Finset.sum_le_sum hu).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (show U ⊆ P.parts from Finset.sdiff_subset)
      (fun _ _ _ => Nat.cast_nonneg _))
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,defects_sum] at hs
  apply le_of_mul_le_mul_right _ (show 0 < α*(P.parts.card:ℝ) by positivity)
  apply (hs.trans hP).trans
  have hle : ((P.parts.card*(P.parts.card-1):ℕ):ℝ) ≤ (P.parts.card:ℝ)^2 := by
    exact_mod_cast (show P.parts.card*(P.parts.card-1) ≤ P.parts.card^2 by
      rw [sq];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact (mul_le_mul hle h hε.le (sq_nonneg _)).trans_eq (by ring)

theorem cleaned_bounds (hP : P.IsUniform G ε) (hp : 0 < P.parts.card)
    (hε : 0 < ε) (hα : 0 < α) (hα' : α ≤ 1/4) (h : ε ≤ α^2) :
    P.parts.card ≤ 2*(cleaned P G ε α).card ∧
    (P.parts.card:ℝ) ≤ (1+2*α)*(cleaned P G ε α).card := by
  have hs := removed_bound hP hp hε hα h
  have he := Finset.card_sdiff_add_card_eq_card
    (show cleaned P G ε α ⊆ P.parts from Finset.filter_subset _ _)
  let Q := cleaned P G ε α
  have hl : ((P.parts \ Q).card:ℝ) + Q.card = P.parts.card := by exact_mod_cast he
  have hq : (P.parts.card:ℝ) ≤ 2*Q.card := by
    change ((P.parts \ Q).card:ℝ) ≤ α*P.parts.card at hs
    linarith only [hs,hl,mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg (α:=ℝ) P.parts.card),
      Nat.cast_nonneg (α:=ℝ) P.parts.card]
  refine ⟨by exact_mod_cast hq,?_⟩
  unfold Q at hl hq
  linarith only [hs,hl,mul_le_mul_of_nonneg_left hq hα.le]

/-- Irregularity in a row of the reduced graph is counted only off
    the diagonal, matching the finpartition convention in Mathlib. -/
def badRow (G : SimpleGraph W) [DecidableRel G.Adj] (B : I → Finset W) (ε : ℝ) (i : I) :=
  Finset.univ.filter fun j => i ≠ j ∧ ¬G.IsUniform ε (B i) (B j)

omit [Fintype W] in
theorem mem_badRow {B : I → Finset W} {i j : I} :
    j ∈ badRow G B ε i ↔ i ≠ j ∧ ¬G.IsUniform ε (B i) (B j) := by
  rw [badRow,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

theorem cleaned_bad (hle : ε ≤ η)
    (i : ↥(cleaned P G ε α)) :
    ((badRow G (fun j : ↥(cleaned P G ε α) => j.val) η i).card:ℝ) ≤ α*P.parts.card := by
  have hi := Finset.mem_filter.mp i.property
  apply le_trans _ hi.2
  rw [Nat.cast_le]
  apply Finset.card_le_card_of_injOn (fun j => (i.val,j.val))
  · intro j hj
    obtain ⟨hne,hb⟩ := mem_badRow.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨(P.mk_mem_nonUniforms G).mpr ⟨hi.1,(Finset.mem_filter.mp j.property).1,
      fun h => hne (Subtype.ext h),fun h => hb (h.mono hle)⟩,rfl⟩
  intro j _ l _ he
  exact Subtype.ext (congrArg Prod.snd he)

end Papers.Shared.Regular
