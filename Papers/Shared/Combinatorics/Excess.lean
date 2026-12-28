module

public import Papers.Shared.Combinatorics.IntegralSelection
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J E : Type*} {r : I → ℕ} {c : J → ℕ} {l : E → I} {d : E → J} [Fintype E]
  {w b : E → ℝ}

/-- Exact integral margins on one side of a weighted bipartite graph. -/
def Margins (l : E → I) (w : E → ℝ) (r : I → ℕ) : Prop :=
  ∀ i, ∑ e : E with l e = i, w e = (r i : ℝ)

theorem Margins.pre_sum (h : Margins l w r) (A : Finset I) :
    ∑ e ∈ pre l A, w e = (↑(∑ i ∈ A, r i) : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := A) (g := l)
    (fun _ he => mem_pre.mp he) w,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh : (pre l A).filter (fun e => l e = i) = Finset.univ.filter (fun e => l e = i) := by
    ext e
    simp only [Finset.mem_filter,mem_pre,Finset.mem_univ,true_and]
    exact and_iff_right_of_imp (fun he => he.symm ▸ hi)
  rw [hh,h i]

theorem Margins.total [Fintype I] (h : Margins l w r) :
    ∑ e, w e = (↑(∑ i, r i) : ℝ) := by
  rw [← h.pre_sum]
  simp [pre]

/-- The sum of allowed excesses over unit capacities must be strictly below one. -/
structure Excess (w b : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  budget : ∀ e, 0 ≤ b e
  bound : ∀ e, w e ≤ 1 + b e
  small : ∑ e, b e < 1

theorem Excess.subset (h : Excess w b) (S : Finset E) :
    ∑ e ∈ S, w e < (S.card : ℝ) + 1 := by
  have hb := Finset.sum_le_sum (s := S) (fun e _ => h.bound e)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hb
  exact hb.trans_lt (add_lt_add_right ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun e _ _ => h.budget e).trans_lt h.small) _)

theorem Excess.cuts (h : Excess w b) (hl : Margins l w r) (hd : Margins d w c) :
    Cuts l d r c := by
  intro A B
  have hu : ∑ e ∈ pre l A, w e ≤ ∑ e ∈ pre l A \ B, w e + ∑ e ∈ B, w e := by
    rw [← Finset.sum_union (show Disjoint (pre l A \ B) B from
      Finset.disjoint_left.mpr fun _ he hb => (Finset.mem_sdiff.mp he).2 hb)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => h.nonneg e)
    intro e he
    by_cases hb : e ∈ B
    · exact Finset.mem_union_right _ hb
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hb⟩)
  have hv : ∑ e ∈ B, w e ≤ ∑ e ∈ pre d (B.image d), w e :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ he => mem_pre.mpr (Finset.mem_image_of_mem _ he)) (fun e _ _ => h.nonneg e)
  rw [hl.pre_sum] at hu
  rw [hd.pre_sum] at hv
  apply Nat.lt_succ_iff.mp
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_succ,Nat.cast_add,add_right_comm]
  exact hu.trans_lt (add_lt_add_of_lt_of_le (h.subset _) hv)

theorem Excess.select [Fintype I] [Fintype J] (h : Excess w b)
    (hl : Margins l w r) (hd : Margins d w c) :
    ∃ A : Finset E, (∀ i, (A.filter fun p => l p = i).card = r i) ∧
      ∀ j, (A.filter fun p => d p = j).card = c j :=
  integral_selection (h.cuts hl hd) (Nat.cast_injective (R := ℝ) (hl.total.symm.trans hd.total))

end Papers.Shared.Rounding
