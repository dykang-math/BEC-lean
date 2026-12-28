module

public import Papers.Shared.GraphTheory.CutComparison
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
open Papers.Shared.PermutationStats

variable {U V : Type*} [Fintype U] [Fintype V]
  {H : SimpleGraph U} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset U} {C : Finset V} {r : U → V} {bad : U → Finset U} {B : ℝ}

omit [Fintype U] in
theorem arcs_image_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset U) (C : Finset V)
    (hr : Function.Injective r) :
    (∑ u ∈ S, ∑ v ∈ S, if r u ∈ C then if r v ∈ C then flag (G.Adj (r u) (r v))
      else 0 else 0) ≤ arcs G C C := by
  let A := S.filter (fun u => r u ∈ C)
  have hs : A.image r ⊆ C := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hu).2
  apply le_trans _ (arcs_mono G hs hs)
  simp only [arcs,into_sum,Finset.sum_image (hr.injOn (s := (A : Set U)))]
  unfold A
  simp only [Finset.sum_filter,Finset.sum_ite_irrel,Finset.sum_const_zero]
  exact le_rfl

omit [Fintype U] in
theorem sum_exceptions (S : Finset U) (bad : U → Finset U) :
    ∑ u ∈ S, ∑ v ∈ S, flag (v ∈ bad u) ≤ ∑ u ∈ S, ((bad u).card : ℝ) := by
  refine Finset.sum_le_sum fun u _ => ?_
  have he (v : U) : flag (v ∈ bad u) = if v ∈ bad u then 1 else 0 := by
    by_cases hv : v ∈ bad u <;> simp [flag,hv]
  simp only [he,Finset.sum_boole,Finset.filter_mem_eq_inter]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

/-- Each exceptional incidence can account for either orientation of a missing edge. -/
theorem arcs_transfer (hr : Function.Injective r)
    (ha : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → v ∉ bad u → u ∉ bad v →
      r u ∈ C ∧ r v ∈ C ∧ G.Adj (r u) (r v)) :
    arcs H S S ≤ arcs G C C + 2*∑ u ∈ S, ((bad u).card : ℝ) := by
  have h (u) (hu : u ∈ S) (v) (hv : v ∈ S) :
      flag (H.Adj u v) ≤
        (if r u ∈ C then if r v ∈ C then flag (G.Adj (r u) (r v)) else 0 else 0)
        + flag (v ∈ bad u) + flag (u ∈ bad v) := by
    have hn := flag_nonneg (G.Adj (r u) (r v))
    have hm := flag_nonneg (v ∈ bad u)
    have hk := flag_nonneg (u ∈ bad v)
    have hp : 0 ≤ (if r u ∈ C then if r v ∈ C then flag (G.Adj (r u) (r v))
        else 0 else 0) := by split_ifs <;> first | exact hn | exact le_rfl
    by_cases he : H.Adj u v
    · by_cases hj : v ∈ bad u
      · have ht : flag (v ∈ bad u) = 1 := by simp [flag,hj]
        linarith only [ht,hp,hk,flag_le_one (H.Adj u v)]
      by_cases hl : u ∈ bad v
      · have ht : flag (u ∈ bad v) = 1 := by simp [flag,hl]
        linarith only [ht,hp,hm,flag_le_one (H.Adj u v)]
      obtain ⟨h₁,h₂,h₃⟩ := ha u hu v hv he hj hl
      simp [flag,h₁,h₂,h₃,he,hj,hl]
    have ht : flag (H.Adj u v) = 0 := by simp [flag,he]
    linarith only [ht,hp,hm,hk]
  have hh := Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (h u hu))
  simp only [Finset.sum_add_distrib] at hh
  have he := sum_exceptions S bad
  have hd := he
  rw [Finset.sum_comm] at hd
  have ht : arcs H S S = ∑ u ∈ S, ∑ v ∈ S, flag (H.Adj u v) := by simp only [arcs,into_sum]
  rw [ht,two_mul,← add_assoc]
  exact hh.trans (add_le_add (add_le_add (arcs_image_le G S C hr) he) hd)

end Papers.Shared.GraphCounts
