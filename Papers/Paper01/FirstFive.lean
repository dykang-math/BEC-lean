module

public import Papers.Paper01.BlockEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V] [Fintype J]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {tests : Finset (GraphTest X V)} {extra : ExtraEdges X V}
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {S T : Finset P}

def rowGraph (G : SimpleGraph X) (extra : ExtraEdges X V) :=
  addListedEdges G (leftLists extra)

def colGraph (F : SimpleGraph V) (extra : ExtraEdges X V) :=
  addListedEdges F (rightLists extra)

def star (G : SimpleGraph X) (tests : Finset (GraphTest X V)) (extra : ExtraEdges X V) :=
  linkGraph (rowGraph G extra) tests

def firstFive (D : Partition P J q) (G : SimpleGraph X) (F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj]
    (B B' : ℝ) (R : X → V → Prop) (tests : Finset (GraphTest X V))
    (extra : ExtraEdges X V) (j : J) : Set ((P ≃ X) × (P ≃ V)) :=
  j1Failure (D.cell j) G F B B' q R ∪
    j2Failure D (star G tests extra) (rowGraph G extra) (colGraph F extra) j ∪
    j3Failure (D.cell j) q tests ∪
    {z | z.2 ∈ blockFailure (D.layout z.1) G F q tests j}

def firstCoeff (m s q B : ℝ) (o : ℕ) : ℝ :=
  2 + 2 * m + 2 * m * linkBound s q B o + 2 * m * s ^ o +
    m * s ^ o * blockCap q + 2 * m ^ 2

/-- J1 through J5 on the same two draws, prior to adding the extra-edge event. -/
theorem firstFive_bound (D : Partition P J q)
    (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (he : GraphZ4 q B B' extra)
    (hq : 0 < q) (hu : q ≤ 1 / 1024)
    (R : X → V → Prop) (σ : P ≃ X) (τ : P ≃ V) (hT : T.card ≤ 3) (hS : S.card ≤ 3)
    (j : J) :
    (given (prescription T σ ×ˢ prescription S τ)).real (firstFive D G F B B' R tests extra j) ≤
      firstCoeff (D.cell j).card s q B o * rate q := by
  have hu' : q ≤ 1 / 2 := by linarith
  have h := (scale_of_z1 hz hq hu').1
  obtain ⟨ha,ha',hb,hb'⟩ := z1_range hz hq hu'
  obtain ⟨hx,hv⟩ := list_bounds he hq ha.le ha'.le
  have hc := (prescription_nonempty T σ).product (prescription_nonempty S τ)
  have h₁ := j1_block h (D.bounds j).1 hz.1 hz.2.1 ha ha' R σ τ hT hS
  have h₂ := j2_block D (star G tests extra) j h hu
    (link_degree hz.1 hx ht hq h.le_one) (augmented_sparse h hz.1 hx hb)
    (augmented_sparse h hz.2.1 hv hb') σ τ hT hS
  have h₃ := j3_block (A := D.cell j) h hu (D.upper j) hb hb' ht σ τ hT hS
  have h₄₅ := j45_two_draws hz ht hq hu' D.slot D.onto D.upper T σ τ hS j
  change _ ≤ (((D.cell j).card : ℝ) * s ^ o * blockCap q +
    2 * ((D.cell j).card : ℝ) ^ 2) * rate q at h₄₅
  apply (given_union_two hc (given_union_two hc (given_union_two hc h₁ h₂) h₃) h₄₅).trans_eq
  unfold firstCoeff
  ring

theorem firstCoeff_mono {m m' : ℝ} (hm : 0 ≤ m) (hm' : m ≤ m') (hs : 0 ≤ s)
    (hq : 0 < q) (hb : 0 ≤ B) (o : ℕ) :
    firstCoeff m s q B o ≤ firstCoeff m' s q B o := by
  unfold firstCoeff linkBound
  gcongr

theorem firstFive_interval {n : ℕ}
    (hs : Real.exp 2 ≤ s) (hg : GraphParameters s ζ ζ' q)
    (hz : GraphZ1 d n s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (he : GraphZ4 q B B' extra)
    (R : X → V → Prop) :
    ∃ D : Partition (Fin n) (Fin (n / ⌈(q ^ 200)⁻¹⌉₊)) q,
      ∀ (σ : Fin n ≃ X) (τ : Fin n ≃ V) (T S : Finset (Fin n)), T.card ≤ 3 → S.card ≤ 3 →
      ∀ j, (given (prescription T σ ×ˢ prescription S τ)).real
        (firstFive D G F B B' R tests extra j) ≤ firstCoeff (blockCap q) s q B o * rate q := by
  obtain ⟨hq,hu,_⟩ := graph_scale hg hs
  have h := (scale_of_z1 hz hq (by linarith)).1
  let D := Partition.interval h
  refine ⟨D, ?_⟩
  intro σ τ T S hT hS j
  have hz' : GraphZ1 d (Fintype.card (Fin n)) s q B B' G F := by rwa [Fintype.card_fin]
  apply (firstFive_bound D hz' ht he hq hu R σ τ hT hS j).trans
  exact mul_le_mul_of_nonneg_right (firstCoeff_mono (Nat.cast_nonneg _) (D.bounds j).2
    ((Real.exp_pos _).le.trans hs) hq ((Nat.cast_nonneg _).trans hz.1) o) (rate_nonneg q)

end Papers.Paper01.Blocks
