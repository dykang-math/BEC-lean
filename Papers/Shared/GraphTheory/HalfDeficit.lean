module

public import Papers.Shared.GraphTheory.ArcTransfer
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
variable {U V : Type*} [Fintype U] [Fintype V]
  {H : SimpleGraph U} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset U} {C : Finset V} {r : U → V} {bad : U → Finset U} {B : ℝ}

/-- The degree slack pays for all altered ordered edges in the neighborhood. -/
theorem half_deficit (hr : Function.Injective r) (hm : (H.maxDegree : ℝ) ≤ B)
    (hs : ∀ u, (H.degree u : ℝ) + 2*(bad u).card ≤ B) (x : U)
    (ha : ∀ u ∈ H.neighborFinset x, u ∉ bad x → ∀ v ∈ H.neighborFinset x, v ∉ bad x →
      H.Adj u v → v ∉ bad u → u ∉ bad v →
      r u ∈ C ∧ r v ∈ C ∧ G.Adj (r u) (r v)) :
    (B^2 - arcs G C C)/2 ≤ B^2 - arcs H (H.neighborFinset x) (H.neighborFinset x) := by
  let S := H.neighborFinset x
  let T := S \ bad x
  have ht : T ⊆ S := Finset.sdiff_subset
  have hb : 0 ≤ B := (Nat.cast_nonneg _).trans hm
  have he : arcs H T T ≤ arcs G C C + 2*∑ u ∈ T, ((bad u).card : ℝ) := by
    apply arcs_transfer hr
    intro u hu v hv
    exact ha u (ht hu) (Finset.mem_sdiff.mp hu).2 v (ht hv) (Finset.mem_sdiff.mp hv).2
  have hc : ((S \ T).card : ℝ) ≤ (bad x).card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hy
    exact Classical.byContradiction fun hn => h₂ (Finset.mem_sdiff.mpr ⟨h₁,hn⟩)
  have hx : (S.card : ℝ) + 2*((S \ T).card : ℝ) ≤ B := by
    have hx := hs x
    rw [← H.card_neighborFinset_eq_degree] at hx
    change (S.card : ℝ) + _ ≤ B at hx
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))).trans hx
  have hw := Finset.sum_le_sum (s := S) fun u _ =>
    (add_le_add (into_le_degree H u S) le_rfl).trans (hs u)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hw
  change arcs H S S + 2*∑ u ∈ S, ((bad u).card : ℝ) ≤ S.card*B at hw
  have hn : ∑ u ∈ T, ((bad u).card : ℝ) ≤ ∑ u ∈ S, ((bad u).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.cast_nonneg _)
  change _ ≤ B^2 - arcs H S S
  linarith only [he,hw,hn,arcs_loss hm S S T T,mul_le_mul_of_nonneg_right hx hb]

end Papers.Shared.GraphCounts
