module

public import Papers.Shared.Probability.FixedBoxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.PermutationStats

open scoped Classical
open Papers.Shared.Listed

variable {V : Type*} [Fintype V]
  {Z : Finset (Finset V)} {E : Finset V → Set (Equiv.Perm V)} {d b r : ℝ}

def touched (Z : Finset (Finset V)) (E : Finset V → Set (Equiv.Perm V))
    (p : V) (w : PairDraw V V V) :=
  ∑ A ∈ Z.filter (fun A => p ∈ A), flag (w.2 ∈ E A)

theorem RareOn.fixed (h : RareOn Z E d b r) (hr : 0 ≤ r)
    (p : V) (T S : Finset V) (σ τ : Equiv.Perm V) (hs : S.card ≤ 1) :
    mean (prescription T σ ×ˢ prescription S τ) (touched Z E p) ≤ b*r := by
  unfold touched
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.frequency p) hr)
  rw [mean_sum _ _ (fun A (w : PairDraw V V V) => flag (w.2 ∈ E A)),← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro A ha
  have ht := prescription_nonempty T σ
  have hu := prescription_nonempty S τ
  rw [mean_flag (ht.product hu),given_product_snd ht hu (E A)]
  exact h.prob A (Finset.mem_filter.mp ha).1 _ _ hs

/-- A value resource costs just one inverse observation. -/
theorem RareOn.visits (h : RareOn Z E d b r) (hr : 0 ≤ r)
    {f : PairDraw V V V → V} (hf : Probe f) :
    mean Finset.univ (fun w => touched Z E (f w) w) ≤ b*r := by
  let σ := Equiv.refl V
  have hn := prescription_nonempty ∅ σ
  rw [← Finset.univ_product_univ,← prescription_empty σ]
  rcases hf with ⟨p,hp⟩|⟨x,hx⟩|⟨v,hv⟩
  · simp only [hp]
    exact h.fixed hr _ _ _ _ _ (by simp)
  · apply mean_product_inverse ∅ σ x hn
    intro ρ _
    apply le_trans _ (h.fixed hr (ρ.symm x) {ρ.symm x} ∅ ρ σ (by simp))
    apply mean_mono_on ((prescription_nonempty _ _).product hn)
    intro z hz
    have he : z.1.symm x = ρ.symm x := z.1.injective (by
      rw [Equiv.apply_symm_apply,mem_prescription.mp (Finset.mem_product.mp hz).1 _
        (Finset.mem_insert_self _ _),Equiv.apply_symm_apply])
    rw [hx,he]
  · rw [mean_product_swap hn hn]
    apply mean_product_inverse ∅ σ v hn
    intro ρ _
    rw [mean_product_swap (prescription_nonempty _ _) hn]
    apply le_trans _ (h.fixed hr (ρ.symm v) ∅ {ρ.symm v} σ ρ (by simp))
    apply mean_mono_on (hn.product (prescription_nonempty _ _))
    intro z hz
    have he : z.2.symm v = ρ.symm v := z.2.injective (by
      rw [Equiv.apply_symm_apply,mem_prescription.mp (Finset.mem_product.mp hz).2 _
        (Finset.mem_insert_self _ _),Equiv.apply_symm_apply])
    change touched Z E (f z) z ≤ _
    rw [hv,he]

theorem RareOn.prob_piece (h : RareOn Z E d b r) (i : Cylinder Z E) :
    boxProb i.1.val i.draw ≤ r := by
  have hh := h.prob i.1.val i.1.property ∅ i.draw.2 (by simp)
  have hn : (Finset.univ : Finset (Equiv.Perm V)).Nonempty := Finset.univ_nonempty
  rw [prescription_empty] at hh
  unfold boxProb
  rw [← Finset.univ_product_univ]
  apply le_trans _ ((given_product_snd hn hn (E i.1.val)).le.trans hh)
  apply given_mono_on (hn.product hn)
  exact fun w _ hw => h.localize _ i.1.property _ i.chosen.1 w.2 (Finset.mem_product.mp hw).2

/-- No restriction on the total number of supports or the order of the permutation. -/
theorem RareOn.avoid (h : RareOn Z E d b r) (hd : 0 ≤ d) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hq : r ≤ 1/4) (hsmall : 4*d*(b*r) ≤ 1/4) :
    ∃ σ : Equiv.Perm V, ∀ A ∈ Z, σ ∉ E A := by
  obtain ⟨w,hw⟩ := exists_avoiding_boxes (fun i : Cylinder Z E => i.1.val)
    Cylinder.draw (fun i => (h.prob_piece i).trans hq)
    (fun i => mul_le_mul_of_nonneg_left (h.size _ i.1.property) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (mul_nonneg hb hr) hsmall
    (fun f hf => (mean_mono_on Finset.univ_nonempty
      (fun z _ => h.pointwise (f z) z)).trans (h.visits hr hf))
  refine ⟨w.2,fun A ha he => ?_⟩
  have hm : box A w ∈ cylinders A E :=
    Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  let i : Cylinder Z E := ⟨⟨A,ha⟩,_,hm⟩
  apply hw i
  rw [i.chosen.2]
  exact mem_box.mpr ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end Papers.Shared.PermutationStats
