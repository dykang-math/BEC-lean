module

public import Papers.Shared.Probability.FairSurvival
public import Papers.Shared.Probability.DensityChange
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W Z : Finset V} {m : ℕ} {Q D A a : ℝ} {b : ℕ → ℝ}
  {p : Law (Fin m → V)}

def setRatio (Q : ℝ) (W Z : Finset V) : ℝ := (W ∩ Z).card/Q

omit [DecidableRel G.Adj] in
theorem Fair.set_ratio (h : Fair G W b Q⁻¹ p) (hq : 4 ≤ Q) (Z : Finset V) :
    p.avg (fun w => setRatio (Q-1) (survivors W w) Z) = setRatio Q W Z :=
  one_ratio_mean hq p _ (h.set_mean Z)

omit [Fintype V] in
theorem set_ratio_change {L : ℝ} (hq : 4 ≤ Q) (hl : 1 ≤ L)
    (hw : (W.card:ℝ) ≤ L*Q) (hm : (m:ℝ) ≤ L) (y : Fin m → V) (Z : Finset V) :
    |setRatio (Q-1) (survivors W y) Z - setRatio Q W Z| ≤ 8*L^2/Q := by
  have ht : W ∩ Z ⊆ (survivors W y ∩ Z) ∪ Finset.univ.image y := by
    intro x hx
    obtain ⟨hw,hz⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_union.mpr (or_iff_not_imp_right.mpr fun hn =>
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw,hn⟩,hz⟩)
  apply one_ratio_change hq hl (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans hw)
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right (survivors_sub W y))))
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    ((Finset.card_le_card ht).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hh
  have hi := Finset.card_image_le (s := Finset.univ) (f := y)
  rw [Finset.card_univ,Fintype.card_fin] at hi
  exact hh.trans (add_le_add le_rfl ((Nat.cast_le.mpr hi).trans hm))

/- Losing one endpoint deletes an ordered pair. Count both possible ends,
including the case in which the same neighbor is seen in both directions. -/
omit [Fintype V] in
theorem count_lost_pairs {E F : Finset (V × V)}
    (he : E ⊆ W ×ˢ W) (hf : ∀ z ∈ E, z.1 ∉ S → z.2 ∉ S → z ∈ F) :
    E.card ≤ F.card + 2*S.card*W.card := by
  have hi : E ⊆ F ∪ ((S ×ˢ W) ∪ (W ×ˢ S)) := by
    intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (he hz)
    simp only [Finset.mem_union,Finset.mem_product]
    exact or_iff_not_imp_right.mpr fun hn =>
      hf z hz (fun h => hn (Or.inl ⟨h,hy⟩)) (fun h => hn (Or.inr ⟨hx,h⟩))
  refine (Finset.card_le_card hi).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left
    ((Finset.card_union_le ..).trans ?_) _))
  rw [Finset.card_product,Finset.card_product]
  exact le_of_eq (by ring)

omit [Fintype V] in
theorem pair_ratio_change {L : ℝ} (hq : 4 ≤ Q)
    (hw : (W.card:ℝ) ≤ L*Q) (hm : (m:ℝ) ≤ L) (y : Fin m → V)
    {E F : Finset (V × V)} (he : E ⊆ W ×ˢ W) (hf : F ⊆ E)
    (hs : ∀ z ∈ E, ¬chosen z.1 y → ¬chosen z.2 y → z ∈ F) :
    |(F.card:ℝ)/((Q-1)*(Q-1-1))-E.card/(Q*(Q-1))| ≤ 8*L^2/Q := by
  apply two_ratio_change hq (Nat.cast_nonneg _)
  · have hh := Finset.card_le_card he
    rw [Finset.card_product] at hh
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2)
    rw [sq]
    exact_mod_cast hh
  · exact Nat.cast_le.mpr (Finset.card_le_card hf)
  have ht := (Nat.cast_le (α := ℝ)).mpr
    (count_lost_pairs (S := Finset.univ.image y) he hs)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at ht
  have hi := Finset.card_image_le (s := Finset.univ) (f := y)
  rw [Finset.card_univ,Fintype.card_fin] at hi
  have hh := mul_le_mul ((Nat.cast_le.mpr hi).trans hm) hw (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hm)
  linarith only [hh,ht]

end Papers.Shared.Draws
