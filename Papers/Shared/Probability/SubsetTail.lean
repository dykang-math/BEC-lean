module

public import Papers.Shared.Probability.SubsetCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical
variable {V : Type*} [Fintype V] {A L : Finset V} {p d η : ℝ}

/-- Local error and local lemma budgets for a rounded sample. -/
structure SampleRange (d η : ℝ) : Prop where
  large : 1 ≤ d
  pos : 0 < η
  small : η ≤ 1/2
  observations : 6*momentOrder η+2 ≤ η*d
  rare : 4*d*(6*d^2*(2*Real.exp (-1/(2*η)))) ≤ 1/4

def misses (L : Finset V) (p d η : ℝ) (A : Finset V) : Set (Equiv.Perm V) :=
  {σ | 4*η*d < |hits A L σ - p*A.card|}

theorem SampleRange.tail (h : SampleRange d η) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : (A.card:ℝ) ≤ d) (hl : (L.card:ℝ) ≤ p * Fintype.card V + 2)
    (T : Finset V) (τ : Equiv.Perm V) (ht : T.card ≤ 1) :
    (given (prescription T τ)).real {σ | hits A L σ > p*A.card + 4*η*d} ≤
      Real.exp (-1/(2*η)) := by
  let ν := p*A.card+η*d
  have hb : MeanBound (3*momentOrder η) (hits A L) ν := by
    intro S π hs
    apply (hits_mean hp hl S π).trans
    have he := Nat.cast_le (α := ℝ) |>.mpr hs
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    dsimp [ν]
    linarith only [he,h.observations]
  rw [hits_eq] at hb
  have hg := permutation_moment_tail
    (linear_local_two (a := fun v => flag (v ∈ A)) (fun _ => flag_nonneg _) L)
    h.pos h.small hb T τ (ht.trans (momentOrder_pos h.pos))
  have hd : 0 ≤ d := le_trans zero_le_one h.large
  have hn : 1 + ν ≤ 3*d := by
    dsimp [ν]
    linarith only [h.large,mul_le_mul_of_nonneg_right hp.2 (Nat.cast_nonneg (α := ℝ) A.card),
      ha,mul_le_mul_of_nonneg_right h.small hd]
  apply le_trans _ hg
  apply given_mono_on (prescription_nonempty _ _)
  intro σ _ hs
  change ν + η*(1+ν) < linearStat _ _ σ
  rw [← hits_eq]
  change p*A.card + 4*η*d < hits A L σ at hs
  have he := mul_le_mul_of_nonneg_left hn h.pos.le
  dsimp [ν] at he ⊢
  linarith only [he,hs]

theorem SampleRange.two_sided (h : SampleRange d η) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : (A.card:ℝ) ≤ d) (hl : p * Fintype.card V ≤ (L.card:ℝ))
    (hu : (L.card:ℝ) ≤ p * Fintype.card V + 2)
    (T : Finset V) (τ : Equiv.Perm V) (ht : T.card ≤ 1) :
    (given (prescription T τ)).real (misses L p d η A) ≤ 2*Real.exp (-1/(2*η)) := by
  have hc : ((Lᶜ).card:ℝ) ≤ (1-p) * Fintype.card V + 2 := by
    rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _)]
    linarith
  have hk : 1-p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  rw [two_mul]
  apply le_trans _ (given_union_two (prescription_nonempty _ _)
    (h.tail hp ha hu T τ ht) (h.tail hk ha hc T τ ht))
  apply given_mono_on (prescription_nonempty _ _)
  intro σ _ hb
  change 4*η*d < |hits A L σ - p*A.card| at hb
  rcases lt_abs.mp hb with h₁|h₂
  · left
    change p*A.card + 4*η*d < hits A L σ
    linarith
  · right
    change (1-p)*A.card + 4*η*d < hits A Lᶜ σ
    linarith only [hits_compl A L σ,h₂]

theorem misses_local (A L : Finset V) (σ : Equiv.Perm V) (hs : σ ∈ misses L p d η A)
    (τ : Equiv.Perm V) (ht : τ ∈ prescription A σ) : τ ∈ misses L p d η A := by
  have he : A ∩ picked L τ = A ∩ picked L σ := by
    ext x
    simp only [Finset.mem_inter,mem_picked]
    by_cases hx : x ∈ A
    · rw [mem_prescription.mp ht _ hx]
    simp [hx]
  unfold misses hits at hs ⊢
  change 4*η*d < |((A ∩ picked L τ).card:ℝ) - p*A.card|
  rw [he]
  exact hs

theorem SampleRange.subset (h : SampleRange d η) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (Z : Finset (Finset V)) (hz : ∀ A ∈ Z, (A.card:ℝ) ≤ d)
    (hf : ∀ x, ((Z.filter fun A => x ∈ A).card:ℝ) ≤ 6*d^2)
    {l : ℕ} (hm : l ≤ Fintype.card V) (hl : p*Fintype.card V ≤ (l:ℝ))
    (hu : (l:ℝ) ≤ p*Fintype.card V + 2) :
    ∃ S : Finset V, S.card = l ∧ ∀ A ∈ Z, |((A ∩ S).card:ℝ) - p*A.card| ≤ 4*η*d := by
  obtain ⟨L,_,he⟩ := Finset.exists_subset_card_eq (hm.trans_eq (Finset.card_univ (α := V)).symm)
  have hh : RareOn Z (misses L p d η) d (6*d^2) (2*Real.exp (-1/(2*η))) :=
    ⟨hz,hf,fun A _ => misses_local A L,fun A ha =>
      h.two_sided hp (hz A ha) (by rwa [he]) (by rwa [he])⟩
  have hd : 0 ≤ d := zero_le_one.trans h.large
  have ht : 2*Real.exp (-1/(2*η)) ≤ 1/4 := by
    apply le_trans _ h.rare
    exact (le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ 6*d^2 by linarith only [one_le_pow₀ h.large (n := 2)])).trans
        (le_mul_of_one_le_left (by positivity) (by linarith only [h.large]))
  obtain ⟨π,hπ⟩ := hh.avoid hd (by positivity) (by positivity) ht h.rare
  exact ⟨picked L π,(picked_size L π).trans he,fun A ha => le_of_not_gt (hπ A ha)⟩

end Papers.Shared.PermutationStats
