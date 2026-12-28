module

public import Papers.Paper01.Parts.Centers

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ : ℝ} {C S U Z : Finset V} {u v w x y z : V}

theorem mem_eligible : z ∈ eligible G γ ↔ vertexDeficit G z < γ := by
  simp [eligible]

theorem mem_outside : v ∈ outside G ε Z ↔ ∀ z ∈ Z, v ∉ cluster G ε z := by
  simp [outside]

theorem Centers.low (g : Centers G ε γ Z) (hz : z ∈ Z) : vertexDeficit G z < γ :=
  mem_eligible.mp (g.sub hz)

theorem Centers.separate (g : Centers G ε γ Z) (h : Scale ε γ)
    (hz : z ∈ Z) (hy : y ∈ Z) (hu : u ∈ cluster G ε z) (hv : u ∈ cluster G ε y) :
    z = y := by
  by_contra he
  exact Finset.disjoint_left.mp (g.disjoint h (Finset.Subset.refl _) _ hz _ hy he) hu hv

theorem Centers.least (g : Centers G ε γ Z) (h : Scale ε γ)
    (hz : z ∈ Z) (hu : u ∈ cluster G ε z) : vertexDeficit G z ≤ vertexDeficit G u := by
  by_contra! hc
  obtain ⟨y,hy,he,hl⟩ := g.cover (mem_eligible.mpr (hc.trans (g.low hz)))
  have heq := g.separate h hz hy hu he
  subst y
  exact hc.not_ge hl

theorem Centers.high (g : Centers G ε γ Z) (hv : v ∈ outside G ε Z) :
    γ ≤ vertexDeficit G v := by
  by_contra! he
  obtain ⟨z,hz,hh,_⟩ := g.cover (mem_eligible.mpr he)
  exact mem_outside.mp hv z hz hh

theorem deficit_total (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, vertexDeficit G v = averageDeficit G * Fintype.card V := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hv|hv
  · have he : (Finset.univ : Finset V) = ∅ :=
      Finset.card_eq_zero.mp (Finset.card_univ.trans hv)
    simp [he,hv]
  rw [averageDeficit_eq_mean G hv,div_mul_cancel₀ _ (Nat.cast_pos.mpr hv).ne']

theorem Centers.outside_bound (g : Centers G ε γ Z) (hg : 0 < γ) :
    ((outside G ε Z).card : ℝ) ≤ averageDeficit G * Fintype.card V / γ := by
  rw [le_div_iff₀ hg,← deficit_total]
  have he := Finset.sum_le_sum (s := outside G ε Z) (fun _ hv => g.high hv)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
    (vertexDeficit_mem G v).1.le)

end Papers.Paper01.Parts
