module

public import Papers.Paper01.RootScale
public import Papers.Paper01.ExtraBlockHits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V] [Fintype J]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {tests : Finset (GraphTest X V)} {extra : ExtraEdges X V}
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {S T : Finset P}

/-- The six failures are all evaluated on the same pair of bijections. -/
def rootFailure (D : Partition P J q) (G : SimpleGraph X) (F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (B B' : ℝ)
    (R : X → V → Prop) (tests : Finset (GraphTest X V)) (extra : ExtraEdges X V) (j : J) :
    Set ((P ≃ X) × (P ≃ V)) :=
  firstFive D G F B B' R tests extra j ∪ j6Failure D G F extra j

/-- At most three prescriptions on each side, including any overlap with later observations. -/
def UnderThree (E : J → Set ((P ≃ X) × (P ≃ V))) (ε : ℝ) : Prop :=
  ∀ (j : J) (T S : Finset P) (σ : P ≃ X) (τ : P ≃ V), T.card ≤ 3 → S.card ≤ 3 →
    (given (prescription T σ ×ˢ prescription S τ)).real (E j) ≤ ε

theorem root_bound (D : Partition P J q)
    (hs : Real.exp 2 ≤ s) (hg : GraphParameters s ζ ζ' q)
    (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (he : GraphZ4 q B B' extra)
    (R : X → V → Prop) :
    UnderThree (rootFailure D G F B B' R tests extra) (envelope s d o ^ 7 * rate q) := by
  intro j T S σ τ hT hS
  obtain ⟨hq,hu,_⟩ := graph_scale hg hs
  have h := (scale_of_z1 hz hq (by linarith)).1
  obtain ⟨hw,hm,ho,hl⟩ := envelope_bounds h hg hs hz.2.2.2.2.1 o
  have hc := (prescription_nonempty T σ).product (prescription_nonempty S τ)
  have h₅ := firstFive_bound D hz ht he hq hu R σ τ hT hS j
  have h₆ := j6_block D hz he hq hu T σ τ hS j
  apply (given_union_two hc h₅ h₆).trans
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (rate_nonneg q)
  have hs₀ := (Real.exp_pos _).le.trans hs
  have hb := (Nat.cast_nonneg _).trans hz.1
  exact (add_le_add_left (firstCoeff_mono (Nat.cast_nonneg _) (D.bounds j).2 hs₀ hq hb o)
    1).trans (coeff_estimate hw hm hs₀ ho hl)

/-- The root failure probability is smaller than any prescribed inverse power.
The threshold does not use N, either graph, the tests or the block index. -/
theorem root_fail (d o k : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s →
    ∀ ζ ζ' q : ℝ, GraphParameters s ζ ζ' q →
    ∀ (P J X V : Type) [Fintype P] [Fintype J] [Fintype X] [Fintype V]
      (D : Partition P J q) (G : SimpleGraph X) (F : SimpleGraph V)
      [DecidableRel G.Adj] [DecidableRel F.Adj] (B B' : ℝ) (R : X → V → Prop)
      (tests : Finset (GraphTest X V)) (extra : ExtraEdges X V),
    GraphZ1 d (Fintype.card P) s q B B' G F → GraphZ3 o s B B' tests → GraphZ4 q B B' extra →
    UnderThree (rootFailure D G F B B' R tests extra) ((s ^ k)⁻¹) := by
  obtain ⟨s₀,hpos,h₀⟩ := scale_threshold d o 7 k
  refine ⟨s₀,hpos,?_⟩
  intro s hs ζ ζ' q hg P J X V _ _ _ _ D G F _ _ B B' R tests extra hz ht he
  obtain ⟨hs',ha⟩ := h₀ s hs
  intro j T S σ τ hT hS
  exact (root_bound D hs' hg hz ht he R j T S σ τ hT hS).trans (ha ζ ζ' q hg)

end Papers.Paper01.Blocks
