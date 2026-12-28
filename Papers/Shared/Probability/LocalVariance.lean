module

public import Papers.Shared.Probability.UniformCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open PermutationStats

variable {Ω V I U J : Type*} [Fintype Ω] [Fintype V] [Fintype U]
  [Nonempty U] {X S T : Finset V} {x y : V} {A : Finset I} {K : Finset J}
  {a b : ℝ} {m d k : ℕ}

variable {D : I → Finset V} {B : I → Finset I}
  {f : I → (V → U) → ℝ}

def centered (f : U → ℝ) (x : U) := f x - (equip U).avg f

theorem centered_avg (f : U → ℝ) : (equip U).avg (centered f) = 0 := by
  unfold centered
  rw [Law.avg_sub,Law.avg_const,sub_self]

theorem Reads.center {g : (V → U) → ℝ} (h : Reads X g) : Reads X (centered g) :=
  fun σ τ he => congrArg (· - (equip _).avg g) (h σ τ he)

theorem centered_abs {f : U → ℝ} (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : U) :
    |centered f x| ≤ 1 := by
  have hn := (equip _).avg_nonneg (f := f) (fun i _ => (h i).1)
  have hu := ((equip _).avg_mono (f := f) (g := fun _ => 1)
    (fun i _ => (h i).2)).trans_eq ((equip _).avg_const 1)
  obtain ⟨hx,hx'⟩ := h x
  rw [centered,abs_le]
  constructor <;> linarith

theorem local_variance (hb : ∀ i ∈ A, (B i).card ≤ d)
    (hd : ∀ i ∈ A, ∀ j ∈ A, j ∉ B i → Disjoint (D i) (D j))
    (hf : ∀ i ∈ A, Reads (D i) (f i))
    (hu : ∀ i ∈ A, ∀ σ, f i σ ∈ Set.Icc (0:ℝ) 1) :
    (equip _).avg (fun σ => (∑ i ∈ A, centered (f i) σ)^2) ≤ (A.card:ℝ)*d := by
  have row (i) (hi : i ∈ A) :
      ∑ j ∈ A, (equip _).avg (fun σ => centered (f i) σ * centered (f j) σ) ≤ d := by
    have h (j) (hj : j ∈ A) :
        (equip _).avg (fun σ => centered (f i) σ * centered (f j) σ) ≤
          if j ∈ B i then 1 else 0 := by
      split
      · refine ((equip _).avg_mono (g := fun _ => 1) (fun σ _ => ?_)).trans_eq
          ((equip _).avg_const _)
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact (mul_le_mul (centered_abs (hu i hi) _) (centered_abs (hu j hj) _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rename_i he
      rw [(hf i hi).center.independent (hf j hj).center (hd _ hi _ hj he),centered_avg,
        zero_mul]
    apply (Finset.sum_le_sum h).trans
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card
      (show (A.filter fun j => j ∈ B i) ⊆ B i from fun _ hj => (Finset.mem_filter.mp hj).2)).trans
      (hb _ hi))
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum,Law.avg_sum]
  exact (Finset.sum_le_sum row).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

/-- A single sample controls every local statistic in a finite family. -/
theorem local_sample (U : Type*) [Fintype U] [Nonempty U] (K : Finset J)
    (f : J → I → (V → U) → ℝ) (hb : ∀ i ∈ A, (B i).card ≤ d)
    (hd : ∀ i ∈ A, ∀ j ∈ A, j ∉ B i → Disjoint (D i) (D j))
    (hf : ∀ t ∈ K, ∀ i ∈ A, Reads (D i) (f t i))
    (hu : ∀ t ∈ K, ∀ i ∈ A, ∀ σ, f t i σ ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hk : (K.card:ℝ)*((A.card:ℝ)*d) ≤ a^2) :
    ∃ σ, ∀ t ∈ K, |(∑ i ∈ A, f t i σ) - (∑ i ∈ A, (equip _).avg (f t i))| ≤ a := by
  let cost (σ) := ∑ t ∈ K, (∑ i ∈ A, centered (f t i) σ)^2
  obtain ⟨σ,_,hσ⟩ := Finset.exists_min_image _ cost (Finset.univ_nonempty)
  have he : cost σ ≤ (equip _).avg cost := ((equip _).avg_const (cost σ)).symm.le.trans
    ((equip _).avg_mono fun τ _ => hσ τ (Finset.mem_univ _))
  have hh : (equip _).avg cost ≤ a^2 := by
    unfold cost
    rw [Law.avg_sum]
    exact (Finset.sum_le_sum (fun t ht => local_variance hb hd (hf t ht) (hu t ht))).trans
      (by rw [Finset.sum_const,nsmul_eq_mul]; exact hk)
  refine ⟨σ,fun t ht => ?_⟩
  have hc := (Finset.single_le_sum (f := fun t => (∑ i ∈ A, centered (f t i) σ)^2)
    (fun _ _ => sq_nonneg _) ht).trans (he.trans hh)
  rw [← Finset.sum_sub_distrib]
  exact (sq_le_sq.mp hc).trans_eq (abs_of_nonneg ha)

end Papers.Shared.Draws
