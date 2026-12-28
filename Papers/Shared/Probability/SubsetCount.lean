module

public import Papers.Shared.Probability.PermutationAvoidance
public import Papers.Shared.Probability.MomentTail
public import Papers.Shared.Probability.ExposeValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical
variable {V : Type*} [Fintype V] {A L : Finset V} {p d η : ℝ}

/-- Vertices sent to slots in a fixed set. -/
def picked (L : Finset V) (σ : Equiv.Perm V) := L.image σ.symm

omit [Fintype V] in
theorem mem_picked {σ : Equiv.Perm V} {x : V} : x ∈ picked L σ ↔ σ x ∈ L := by
  simp [picked,Finset.mem_image,Equiv.symm_apply_eq]

omit [Fintype V] in
theorem picked_size (L : Finset V) (σ : Equiv.Perm V) :
    (picked L σ).card = L.card :=
  Finset.card_image_of_injective _ σ.symm.injective

def hits (A L : Finset V) (σ : Equiv.Perm V) : ℝ := (A ∩ picked L σ).card

theorem hits_eq (A L : Finset V) :
    hits A L = linearStat (fun v => flag (v ∈ A)) L := by
  funext σ
  have he : A ∩ picked L σ = Finset.univ.filter (fun v => v ∈ A ∧ σ v ∈ L) := by
    ext x
    simp [mem_picked]
  rw [hits,he,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ha : v ∈ A <;> simp [linearTerm,flag,ha]

theorem hits_compl (A L : Finset V) (σ : Equiv.Perm V) :
    hits A L σ + hits A Lᶜ σ = (A.card:ℝ) := by
  have he : A ∩ picked Lᶜ σ = A \ (A ∩ picked L σ) := by
    ext x
    simp only [Finset.mem_inter,mem_picked,Finset.mem_compl,Finset.mem_sdiff]
    tauto
  rw [hits,hits,he,← Nat.cast_add,Finset.card_sdiff_of_subset Finset.inter_subset_left,
    Nat.add_sub_of_le (Finset.card_le_card Finset.inter_subset_left)]

theorem ratio_hits {t x l m : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hm : x ≤ m) (hl : l ≤ p*(m+t)+2) :
    x*l/m ≤ p*x+t+2 := by
  rcases (hx.trans hm).eq_or_lt with he|he
  · rw [← he,div_zero]
    have h := hp.1
    positivity
  apply (div_le_iff₀ he).mpr
  linarith only [mul_le_mul_of_nonneg_left hl hx,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ t+2 by positivity),
    mul_le_mul_of_nonneg_right hp.2 (mul_nonneg hx ht)]

theorem hits_mean (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : (L.card:ℝ) ≤ p * Fintype.card V + 2)
    (S : Finset V) (σ : Equiv.Perm V) :
    mean (prescription S σ) (hits A L) ≤ p*A.card+2*S.card+2 := by
  rw [hits_eq]
  let a (v : V) := flag (v ∈ A)
  have hu (T : Finset V) : ∑ v ∈ T, a v ≤ (T.card:ℝ) := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s := T) (fun v _ => flag_le_one (v ∈ A))
  have hm := hu Sᶜ
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _)] at hm
  have ht : ∑ v ∈ Sᶜ, a v ≤ (A.card:ℝ) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ)
      (fun v _ _ => flag_nonneg (v ∈ A))).trans_eq
    rw [← Finset.sum_subset (f := fun i => flag (i ∈ A)) (Finset.subset_univ A)
      (fun x _ hx => ite_eq_right hx),Finset.sum_congr rfl
      (show ∀ x ∈ A, flag (x ∈ A) = 1 from fun x hx => ite_eq_left hx)]
    simp
  apply (linear_mean_le S σ (a := a) (fun _ => flag_nonneg _) L).trans
  have hc := ratio_hits hp (Nat.cast_nonneg (α := ℝ) S.card)
    (Finset.sum_nonneg (fun _ _ => flag_nonneg _)) hm (l := L.card) (by simpa using hl)
  unfold freeSize
  linarith only [hu S,hc,mul_le_mul_of_nonneg_left ht hp.1]

end Papers.Shared.PermutationStats
