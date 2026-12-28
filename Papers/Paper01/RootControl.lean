module

public import Papers.Paper01.RootLocality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V] [Fintype J]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ}

/-- Quantitative hypotheses for the local lemma on the two draws.
The exponents pay for four resources per exposed position and the local weight. -/
structure LocalControl (D : Partition P J q) (K : SimpleGraph X)
    (E : J → Set ((P ≃ X) × (P ≃ V))) (W ε : ℝ) : Prop where
  two : 2 ≤ W
  nonneg : 0 ≤ ε
  cap : (blockCap q : ℝ) ≤ W
  degree : ∀ x, ((close K x).card : ℝ) ≤ W
  localEvent : Determined D K E
  prob : UnderThree E ε
  small : W ^ 7 * ε ≤ 1 / 4

theorem root_control (d o : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s → Real.exp 2 ≤ s ∧
      ∀ ζ ζ' q : ℝ, GraphParameters s ζ ζ' q →
      ∀ (n : ℕ) (X V : Type) [Fintype X] [Fintype V] (G : SimpleGraph X) (F : SimpleGraph V)
        [DecidableRel G.Adj] [DecidableRel F.Adj] (B B' : ℝ) (R : X → V → Prop)
        (tests : Finset (GraphTest X V)) (extra : ExtraEdges X V),
      GraphZ1 d n s q B B' G F → GraphZ3 o s B B' tests → GraphZ4 q B B' extra →
      ∃ D : Partition (Fin n) (Fin (n / ⌈(q ^ 200)⁻¹⌉₊)) q,
        LocalControl D (star G tests extra) (rootFailure D G F B B' R tests extra)
          (envelope s d o) (envelope s d o ^ 7 * rate q) := by
  obtain ⟨s₀,h₀,hth⟩ := scale_threshold d o 14 2
  refine ⟨s₀,h₀,?_⟩
  intro s hs
  obtain ⟨hs',hb⟩ := hth s hs
  refine ⟨hs',?_⟩
  intro ζ ζ' q hg n X V _ _ G F _ _ B B' R tests extra hz ht he
  obtain ⟨hq,hu,_⟩ := graph_scale hg hs'
  have h := (scale_of_z1 hz hq (by linarith)).1
  obtain ⟨hw,hm,_,hl⟩ := envelope_bounds h hg hs' hz.2.2.2.2.1 o
  have hE := (list_bounds he hq ((Nat.cast_nonneg _).trans hz.1)
    ((Nat.cast_nonneg _).trans hz.2.1)).1
  let D := Partition.interval h
  have hw₀ : 0 ≤ envelope s d o := by linarith
  have hz' : GraphZ1 d (Fintype.card (Fin n)) s q B B' G F := by rwa [Fintype.card_fin]
  refine ⟨D,hw,mul_nonneg (pow_nonneg hw₀ _) (rate_nonneg q),hm,
    fun x => (link_degree hz.1 hE ht hq h.le_one x).trans hl,
    root_local D G F tests R he,root_bound D hs' hg hz' ht he R,?_⟩
  rw [← mul_assoc, ← pow_add]
  apply (hb ζ ζ' q hg).trans
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (4:ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) (scale_two hs') _))

end Papers.Paper01.Blocks
