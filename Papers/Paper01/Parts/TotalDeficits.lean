module

public import Papers.Paper01.Parts.UnitTotals
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε} {Z : Finset V} {z x : V}

theorem Candidates.part_half (h : Candidates f γ a) (s : Scale ε γ) (hz : z ∈ f.Z) :
    width G ≤ 2*((cluster G ε z).card : ℝ) := by
  have h₀ : a ≤ 1/2 := h.small.trans
    ((pow_le_of_le_one s.pos.le (s.small.trans (by norm_num)) (by decide : 60 ≠ 0)).trans
      (s.small.trans (by norm_num)))
  linarith only [(abs_le.mp (h.size _ hz)).1,mul_le_mul_of_nonneg_right h₀ (width_pos G).le]

theorem Candidates.center_count (h : Candidates f γ a) (s : Scale ε γ) :
    (f.Z.card:ℝ) * width G ≤ 2*Fintype.card V := by
  have ht := Finset.sum_le_sum fun z hz => h.part_half s (z := z) hz
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum] at ht
  have hk := h.cluster_total s
  have hn : ∑ z ∈ f.Z, (cluster G ε z).card ≤ Fintype.card V := by omega
  exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))

theorem Candidates.tolerance_sum (h : Candidates f γ a) (s : Scale ε γ) :
    (∑ z ∈ f.Z, tolerance G ε z)*ε ≤ 2*(averageDeficit G * Fintype.card V) := by
  have hs := h.centers.decomposition s
  have ht (z) (hz : z ∈ f.Z) :
      tolerance G ε z * ε ≤ 2*∑ v ∈ cluster G ε z, vertexDeficit G v := by
    have hh := Finset.sum_le_sum (s := cluster G ε z) (fun _ hv => (hs.parts z hz).least _ hv)
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    rw [tolerance,div_mul_cancel₀ _ s.pos.ne']
    linarith only [hh,mul_le_mul_of_nonneg_left (h.part_half s hz) (vertexDeficit_mem G z).1.le]
  have hh := Finset.sum_le_sum ht
  have hd : (f.Z : Set V).PairwiseDisjoint (cluster G ε) := hs.disjoint
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_biUnion hd] at hh
  rw [← deficit_total]
  exact hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun v _ _ => (vertexDeficit_mem G v).1.le)) (by norm_num))

theorem FullQuota.pair_shortfall (h : FullQuota f γ a) (s : Scale ε γ) (i : ↥f.Z) :
    ((f.M i.val).card : ℝ) + f.shortfall i ≤ 28*tolerance G ε i.val + 2 := by
  have hp := (h.centers.decomposition s).parts _ i.property
  rw [h.fits.real,h.exact_count _ i.property]
  linarith only [quota_ceiling G ε i.val hp s.pos,(abs_le.mp hp.size).1]

theorem FullQuota.local_total (h : FullQuota f γ a) (s : Scale ε γ) :
    (Fintype.card f.Node:ℝ) + ∑ i, (f.shortfall i:ℝ) ≤
    57 * (averageDeficit G * Fintype.card V / γ) + 2*f.Z.card := by
  let b := averageDeficit G * Fintype.card V / γ
  have hb : (f.free.card : ℝ) ≤ b := h.centers.outside_bound s.gamma
  have h₀ := (Nat.cast_nonneg _).trans hb
  have ht : ∑ z ∈ f.Z, tolerance G ε z ≤ 2*b := by
    apply le_of_mul_le_mul_right _ s.pos
    apply (h.tolerance_sum s).trans
    have he : b*γ = averageDeficit G * Fintype.card V :=
      div_mul_cancel₀ _ s.gamma.ne'
    linarith only [he,mul_le_mul_of_nonneg_left s.le h₀,mul_nonneg h₀ s.gamma.le]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.pair_shortfall s i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
    Finset.sum_coe_sort f.Z (fun z => ((f.M z).card:ℝ)),Finset.sum_coe_sort f.Z (tolerance G ε)] at hh
  rw [h.node_total s,Nat.cast_add,Nat.cast_sum]
  change _ ≤ 57*b + _
  linarith only [hb,ht,hh]

end Papers.Paper01.Parts
