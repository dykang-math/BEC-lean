module

public import Papers.Paper01.RootControl
public import Papers.Shared.Probability.BoxAvoidance
public import Papers.Shared.Probability.MeanExposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared.Listed

universe u
variable {P J : Type*} {X V : Type u} [Fintype P] [Fintype J] [Fintype X] [Fintype V]
  {q W ε : ℝ} {D : Partition P J q} {K : SimpleGraph X}
  {E : J → Set (PairDraw P X V)}

/-- The number of failures linked to a fixed interval in the sampled layout. -/
def visits (D : Partition P J q) (K : SimpleGraph X) (E : J → Set (PairDraw P X V))
    (k : J) (z : PairDraw P X V) :=
  ∑ j, flag (z ∈ E j ∧ Linked D K z.1 k j)

omit [Fintype V] in
theorem visits_le (D : Partition P J q) (K : SimpleGraph X) (E : J → Set (PairDraw P X V))
    (k : J) (z : PairDraw P X V) :
    visits D K E k z ≤ ∑ p ∈ D.cell k, ∑ y ∈ close K (z.1 p),
      flag (z ∈ E (D.slot (z.1.symm y))) := by
  let B := (D.cell k).sigma (fun p => close K (z.1 p))
  let g := fun a : Σ _ : P, X => D.slot (z.1.symm a.2)
  have hm : ∀ a ∈ B, g a ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  rw [Finset.sum_sigma' _ (fun p => close K (z.1 p))
    (fun _ y => flag (z ∈ E (D.slot (z.1.symm y)))), ← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : z ∈ E j ∧ Linked D K z.1 k j
  · obtain ⟨p,hp,y,hy,rfl⟩ := (linked_iff D K _ _ _).mp h.2
    have ha : (⟨p,y⟩ : Σ _ : P, X) ∈ B.filter (fun a => g a = D.slot (z.1.symm y)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hp,hy⟩, rfl⟩
    apply le_trans _ (Finset.single_le_sum
      (fun a _ => flag_nonneg (z ∈ E (D.slot (z.1.symm a.2)))) ha)
    simp [flag, h]
  · rw [flag, ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ => flag_nonneg _

omit [Fintype J] in
/-- Once the inverse position is known, the block in the event is fixed. -/
theorem LocalControl.value_event (h : LocalControl D K E W ε)
    (σ : P ≃ X) (τ : P ≃ V) (y : X) {T S : Finset P} (ht : T.card ≤ 2) (hs : S.card ≤ 3) :
    mean (prescription T σ ×ˢ prescription S τ)
      (fun z => flag (z ∈ E (D.slot (z.1.symm y)))) ≤ ε := by
  have hd := prescription_nonempty S τ
  rw [mean_flag ((prescription_nonempty T σ).product hd)]
  apply given_product_inverse T σ y hd
  intro ρ _
  apply le_trans _ (h.prob (D.slot (ρ.symm y)) (insert (ρ.symm y) T) S ρ τ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht)) hs)
  apply given_mono_on ((prescription_nonempty _ _).product hd)
  intro z hz hf
  have he : z.1.symm y = ρ.symm y := z.1.injective (by
    rw [Equiv.apply_symm_apply, mem_prescription.mp (Finset.mem_product.mp hz).1 _
      (Finset.mem_insert_self _ _), Equiv.apply_symm_apply])
  change z ∈ E (D.slot (z.1.symm y)) at hf
  rwa [he] at hf

omit [Fintype J] in
theorem LocalControl.close_average (h : LocalControl D K E W ε)
    (σ : P ≃ X) (τ : P ≃ V) (p : P) {T S : Finset P} (ht : T.card ≤ 1) (hs : S.card ≤ 3) :
    mean (prescription T σ ×ˢ prescription S τ)
      (fun z => ∑ y ∈ close K (z.1 p), flag (z ∈ E (D.slot (z.1.symm y)))) ≤ W * ε := by
  have hd := prescription_nonempty S τ
  apply mean_product_reveal T {p} σ hd
  intro ρ _
  rw [Finset.union_comm, Finset.singleton_union]
  let C := prescription (insert p T) ρ ×ˢ prescription S τ
  let f := fun (y : X) (z : PairDraw P X V) => flag (z ∈ E (D.slot (z.1.symm y)))
  have hn : C.Nonempty := (prescription_nonempty _ _).product hd
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.degree (ρ p)) h.nonneg)
  apply le_trans (b := mean C (fun z => ∑ y ∈ close K (ρ p), f y z))
  · apply mean_mono_on hn
    intro z hz
    rw [mem_prescription.mp (Finset.mem_product.mp hz).1 p (Finset.mem_insert_self _ _)]
  rw [mean_sum C _ f, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y _ => h.value_event ρ τ y
    ((Finset.card_insert_le p T).trans (Nat.succ_le_succ ht)) hs

theorem LocalControl.visits_mean (h : LocalControl D K E W ε)
    (σ : P ≃ X) (τ : P ≃ V) (k : J) {T S : Finset P} (ht : T.card ≤ 1) (hs : S.card ≤ 3) :
    mean (prescription T σ ×ˢ prescription S τ) (visits D K E k) ≤ W ^ 2 * ε := by
  have hc := (prescription_nonempty T σ).product (prescription_nonempty S τ)
  have hw : 0 ≤ W := le_trans (by norm_num) h.two
  have hk := (D.bounds k).2.trans h.cap
  rw [sq, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (mul_nonneg hw h.nonneg))
  apply le_trans (mean_mono_on hc (fun z _ => visits_le D K E k z))
  rw [mean_sum _ _ (fun p z => ∑ y ∈ close K (z.1 p), flag (z ∈ E (D.slot (z.1.symm y)))),
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => h.close_average σ τ p ht hs

theorem LocalControl.probe_mean [Nonempty (PairDraw P X V)]
    (h : LocalControl D K E W ε) {f : PairDraw P X V → P} (hf : Probe f) :
    mean Finset.univ (fun z => visits D K E (D.slot (f z)) z) ≤ W ^ 2 * ε := by
  obtain ⟨σ,τ⟩ : PairDraw P X V := Classical.choice inferInstance
  have hn := prescription_nonempty ∅ σ
  have hm := prescription_nonempty ∅ τ
  rw [← Finset.univ_product_univ, ← prescription_empty σ, ← prescription_empty τ]
  rcases hf with ⟨p,hp⟩|⟨x,hx⟩|⟨v,hv⟩
  · simp only [hp]
    exact h.visits_mean σ τ (D.slot p) (by simp) (by simp)
  · apply mean_product_inverse ∅ σ x hm
    intro ρ _
    let T := insert (ρ.symm x) (∅ : Finset P)
    apply le_trans _ (h.visits_mean (T := T) (S := ∅) ρ τ (D.slot (ρ.symm x))
      (by simp [T]) (by simp))
    apply mean_mono_on ((prescription_nonempty _ _).product hm)
    intro z hz
    have he : z.1.symm x = ρ.symm x := z.1.injective (by
      rw [Equiv.apply_symm_apply, mem_prescription.mp (Finset.mem_product.mp hz).1 _
        (Finset.mem_insert_self _ _), Equiv.apply_symm_apply])
    rw [hx, he]
  · rw [mean_product_swap hn hm]
    apply mean_product_inverse ∅ τ v hn
    intro π _
    rw [mean_product_swap (prescription_nonempty _ _) hn]
    let S := insert (π.symm v) (∅ : Finset P)
    apply le_trans _ (h.visits_mean (T := ∅) (S := S) σ π (D.slot (π.symm v))
      (by simp) (by simp [S]))
    apply mean_mono_on (hn.product (prescription_nonempty _ _))
    intro z hz
    have he : z.2.symm v = π.symm v := z.2.injective (by
      rw [Equiv.apply_symm_apply, mem_prescription.mp (Finset.mem_product.mp hz).2 _
        (Finset.mem_insert_self _ _), Equiv.apply_symm_apply])
    change visits D K E (D.slot (f z)) z ≤ _
    rw [hv, he]

end Papers.Paper01.Blocks
