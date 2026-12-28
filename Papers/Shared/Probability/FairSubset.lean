module

public import Papers.Shared.Probability.EqualMixture
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} {W : Finset V}

theorem flag_card (S : Finset V) (hs : S ⊆ W) :
    ∑ x ∈ W, flag (x ∈ S) = (S.card:ℝ) := by
  rw [← Finset.sum_subset hs (f := fun x => flag (x ∈ S))
    (fun i _ hn => by simp [flag,hn])]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => by simp [flag,hx])]
  simp

/-- It suffices to have equal inclusion probabilities, without a particular joint law. -/
theorem fair_subset {k : ℕ} (hk : 0 < k) (hw : k ≤ W.card) :
    ∃ p : Law ↥(W.powersetCard k), ∀ x ∈ W, p.prob (fun Z => x ∈ Z.val) =
      (k:ℝ)/W.card := by
  have hp : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (hk.trans_le hw)
  have hu : (k:ℝ)/W.card ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hw)
  let f := fun (Z : ↥(W.powersetCard k)) x => (-1:ℝ)*flag (x ∈ Z.val)
  obtain ⟨p,he⟩ := equalize hk hw f ((-1:ℝ)*(k/W.card))
    (by
      intro Z
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp Z.property
      simp only [f,← Finset.mul_sum,flag_card Z.val hs,hc,mul_left_comm (W.card:ℝ) (-1),
        mul_div_cancel₀ _ hp.ne'])
    (by intro Z x hx; simp [f,flag,hx,hu])
    (by intro Z x _ hx; simp [f,flag,hx]; positivity)
  refine ⟨p,fun x hx => ?_⟩
  have he' := he x hx
  unfold f at he'
  rw [p.avg_mul,neg_one_mul,neg_one_mul,neg_inj] at he'
  exact he'

/-- The uniform law on a nonempty finite set, indexed by its members. -/
def flat (hw : 0 < W.card) : Law ↥W where
  mass _ := (W.card:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hw).ne']

def sectionOf (W : Finset V) (E : V → Prop) := W.filter E

theorem mem_sectionOf {E : V → Prop} {x : V} :
    x ∈ sectionOf W E ↔ x ∈ W ∧ E x := Finset.mem_filter

theorem flat_prob (hw : 0 < W.card) (E : V → Prop) :
    (flat hw).prob (fun x => E x.val) = ((sectionOf W E).card:ℝ)/W.card := by
  simp only [Law.prob,Law.avg,flat,← Finset.sum_mul,div_eq_mul_inv]
  change (∑ x ∈ W.attach, flag (E x.val)) * _ = _
  rw [Finset.sum_attach W (fun x => flag (E x))]
  simp [flag,sectionOf]

theorem flat_point (hw : 0 < W.card) {x : V} (hx : x ∈ W) :
    (flat hw).prob (fun y => y.val = x) = (W.card:ℝ)⁻¹ := by
  have he : sectionOf W (fun y => y = x) = {x} := by
    ext y
    simp [mem_sectionOf]
    exact fun he => he.symm ▸ hx
  rw [flat_prob hw (fun y => y = x),he,Finset.card_singleton,Nat.cast_one,one_div]

theorem flat_avoid (hw : 0 < W.card) (C : Finset V) :
    1 - C.card/(W.card:ℝ) ≤ (flat hw).prob (fun x => x.val ∉ C) := by
  have hp : 0 < (W.card:ℝ) := Nat.cast_pos.mpr hw
  have he : W ⊆ C ∪ sectionOf W (fun x => x ∉ C) := by
    intro x hx
    simp [mem_sectionOf,hx]
    exact em _
  have ht := (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card he).trans (Finset.card_union_le ..))
  rw [Nat.cast_add] at ht
  rw [flat_prob hw (fun x => x ∉ C),← div_self hp.ne',← sub_div,div_le_div_iff_of_pos_right hp]
  linarith

end Papers.Shared.Draws
