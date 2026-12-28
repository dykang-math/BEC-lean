module

public import Papers.Shared.Probability.FiniteSimplex
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

variable {I V : Type*} [Fintype I]

/-- A finite family of vectors admitting no strict separator from zero
has a probability mixture equal to zero. -/
theorem zero_mix (W : Finset V) (b : I → V → ℝ)
    (h : ∀ c : V → ℝ, ∃ i, (∑ x ∈ W, c x * b i x) ≤ 0) :
    ∃ p : Law I, ∀ x ∈ W, p.avg (fun i => b i x) = 0 := by
  obtain ⟨i,_⟩ := h (fun _ => 0)
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨p,hp⟩ := minimum_cost W b
  let c := fun x => p.avg (fun i => b i x)
  have hz : (∑ x ∈ W, (c x)^2) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg (fun x _ => sq_nonneg _))
    by_contra! he
    obtain ⟨j,hj⟩ := h c
    obtain ⟨t,ht,hl⟩ := descent he (Finset.sum_nonneg (s := W)
      (f := fun x => (b j x)^2) (fun _ _ => sq_nonneg _))
    have hh := hp (p.blend (Law.point j) ht)
    simp only [Law.blend_avg, Law.point_avg] at hh
    exact hl.not_ge (hh.trans (square_mix W c (b j) ht hj))
  refine ⟨p,fun x hx => ?_⟩
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (c i))).mp hz x hx)

/-- A top h-element set and a separating level, obtained by maximizing its sum. -/
theorem top_level {h : ℕ} {W : Finset V} (hh : 0 < h) (hle : h ≤ W.card)
    (c : V → ℝ) :
    ∃ Z ∈ W.powersetCard h, ∃ a : ℝ,
      (∀ x ∈ Z, a ≤ c x) ∧ ∀ x ∈ W, x ∉ Z → c x ≤ a := by
  obtain ⟨B,hB,hc⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨Z,hZ,hb⟩ := (W.powersetCard h).exists_max_image (fun Z => ∑ x ∈ Z, c x)
    ⟨B,Finset.mem_powersetCard.mpr ⟨hB,hc⟩⟩
  obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hZ
  obtain ⟨y,hy,hm⟩ := Z.exists_min_image c (Finset.card_pos.mp (he.symm ▸ hh))
  refine ⟨Z,hZ,c y,hm,fun x hx hnx => ?_⟩
  have hj : x ∉ Z.erase y := fun h' => hnx (Finset.mem_of_mem_erase h')
  have ht := hb (insert x (Z.erase y)) (Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset hx ((Finset.erase_subset ..).trans hs),by
      rw [Finset.card_insert_of_notMem hj,Finset.card_erase_add_one hy,he]⟩)
  rw [Finset.sum_insert hj,← Finset.sum_erase_add _ c hy] at ht
  linarith

theorem equalize {h : ℕ} {W : Finset V} (hh : 0 < h) (hle : h ≤ W.card)
    (f : ↥(W.powersetCard h) → V → ℝ) (u : ℝ)
    (hfix : ∀ Z, ∑ x ∈ W, f Z x = W.card*u)
    (hlo : ∀ Z, ∀ x ∈ Z.val, f Z x ≤ u)
    (hhi : ∀ Z, ∀ x ∈ W, x ∉ Z.val → u ≤ f Z x) :
    ∃ p : Law ↥(W.powersetCard h), ∀ x ∈ W, p.avg (fun Z => f Z x) = u := by
  let b := fun Z x => f Z x - u
  suffices hs : ∀ c : V → ℝ, ∃ Z, (∑ x ∈ W, c x*b Z x) ≤ 0 by
    obtain ⟨p,hp⟩ := zero_mix W b hs
    exact ⟨p,fun x hx => by simpa only [b,p.avg_sub,p.avg_const,sub_eq_zero] using hp x hx⟩
  intro c
  obtain ⟨Z,hZ,a,ha,hb⟩ := top_level hh hle c
  let z : ↥(W.powersetCard h) := ⟨Z,hZ⟩
  have he : ∑ x ∈ W, b z x = 0 := by
    simp only [b,Finset.sum_sub_distrib,hfix,Finset.sum_const,nsmul_eq_mul,sub_self]
  have hl : (∑ x ∈ W, (c x-a)*b z x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    by_cases hxz : x ∈ Z
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha x hxz))
        (sub_nonpos.mpr (hlo z x hxz))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb x hx hxz))
      (sub_nonneg.mpr (hhi z x hx hxz))
  refine ⟨z,?_⟩
  simpa only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,he,mul_zero,sub_zero] using hl

end Papers.Shared.Draws
