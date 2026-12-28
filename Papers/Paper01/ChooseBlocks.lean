module

public import Papers.Paper01.RootPieces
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

omit [Fintype J] in
theorem LocalControl.piece_size (h : LocalControl D K E W ε) (i : Piece D K E) :
    4 * (i.area.card : ℝ) ≤ W ^ 5 := by
  have hw : 0 ≤ W := (by norm_num : (0:ℝ) ≤ 2).trans h.two
  have hk := (D.bounds i.1).2.trans h.cap
  have hu : (i.area.card : ℝ) ≤ W ^ 3 := by
    calc
      _ ≤ (D.cell i.1).card * W * blockCap q := exposed_bound D K _ _ h.degree
      _ ≤ W * W * W := mul_le_mul (mul_le_mul_of_nonneg_right hk hw) h.cap
        (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  rw [show (5:ℕ) = 2+3 from rfl, pow_add]
  exact mul_le_mul (by nlinarith [h.two]) hu (Nat.cast_nonneg _) (sq_nonneg _)

omit [Fintype J] in
theorem LocalControl.piece_prob (h : LocalControl D K E W ε) (i : Piece D K E) :
    boxProb i.area i.rep ≤ 1 / 4 := by
  have : Nonempty (PairDraw P X V) := ⟨i.rep⟩
  have ht := h.prob i.1 ∅ ∅ i.rep.1 i.rep.2 (by simp) (by simp)
  rw [prescription_empty, prescription_empty, Finset.univ_product_univ] at ht
  apply le_trans (given_mono_on Finset.univ_nonempty (fun _ _ hw => i.subset h.localEvent hw))
  apply ht.trans
  exact (le_mul_of_one_le_left h.nonneg (one_le_pow₀ ((by norm_num :
    (1:ℝ) ≤ 2).trans h.two) (n := 7))).trans h.small

/-- Local failure bounds after three observations suffice for simultaneous avoidance. -/
theorem LocalControl.avoid [Nonempty (PairDraw P X V)] (h : LocalControl D K E W ε) :
    ∃ w : PairDraw P X V, ∀ j, w ∉ E j := by
  have hw : 0 ≤ W := (by norm_num : (0:ℝ) ≤ 2).trans h.two
  have hs : W ^ 5 * (W ^ 2 * ε) ≤ 1/4 := by
    rw [← mul_assoc, ← pow_add]
    exact h.small
  obtain ⟨w,hw'⟩ := exists_avoiding_boxes (Piece.area (D := D) (K := K) (E := E))
    Piece.rep h.piece_prob h.piece_size (pow_nonneg hw _)
    (mul_nonneg (sq_nonneg _) h.nonneg) hs (fun _ hf =>
      (mean_mono_on Finset.univ_nonempty
        (fun z _ => visits_pieces_le h.localEvent _ z)).trans (h.probe_mean hf))
  refine ⟨w, fun j hj => ?_⟩
  obtain ⟨i,_,hi⟩ := piece_cover (D := D) (K := K) hj
  exact hw' i hi

/-- All six requirements on a single common realization. -/
structure Chosen (D : Partition P J q) (G : SimpleGraph X) (F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (B B' : ℝ) (R : X → V → Prop)
    (tests : Finset (GraphTest X V)) (extra : ExtraEdges X V)
    (σ : P ≃ X) (τ : P ≃ V) : Prop where
  j1 : ∀ j, (σ,τ) ∉ j1Failure (D.cell j) G F B B' q R
  j2 : ∀ j, (σ,τ) ∉ j2Failure D (star G tests extra) (rowGraph G extra) (colGraph F extra) j
  j3 : ∀ j, (σ,τ) ∉ j3Failure (D.cell j) q tests
  j45 : ∀ j, τ ∉ blockFailure (D.layout σ) G F q tests j
  j6 : ∀ j, ((common D σ τ (rowTargets G extra) (colTargets F extra) j).card : ℝ) ≤ (q ^ 10)⁻¹

theorem choose_blocks (d o : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s → Real.exp 2 ≤ s ∧
    ∀ ζ ζ' q : ℝ, GraphParameters s ζ ζ' q →
    ∀ (n : ℕ) (X V : Type) [Fintype X] [Fintype V],
    Fintype.card X = n → Fintype.card V = n →
    ∀ (G : SimpleGraph X) (F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
      (B B' : ℝ) (R : X → V → Prop) (tests : Finset (GraphTest X V)) (extra : ExtraEdges X V),
    GraphZ1 d n s q B B' G F → GraphZ3 o s B B' tests → GraphZ4 q B B' extra →
    ∃ (D : Partition (Fin n) (Fin (n / ⌈(q ^ 200)⁻¹⌉₊)) q) (σ : Fin n ≃ X) (τ : Fin n ≃ V),
      Chosen D G F B B' R tests extra σ τ := by
  obtain ⟨s₀,h₀,h⟩ := root_control d o
  refine ⟨s₀,h₀,fun s hs => ⟨(h s hs).1,?_⟩⟩
  intro ζ ζ' q hg n X V _ _ hx hv G F _ _ B B' R tests extra hz ht he
  obtain ⟨D,hc⟩ := (h s hs).2 ζ ζ' q hg n X V G F B B' R tests extra hz ht he
  have : Nonempty (PairDraw (Fin n) X V) :=
    ⟨Fintype.equivOfCardEq ((Fintype.card_fin n).trans hx.symm),
     Fintype.equivOfCardEq ((Fintype.card_fin n).trans hv.symm)⟩
  obtain ⟨⟨σ,τ⟩,ha⟩ := hc.avoid
  exact ⟨D,σ,τ,
    fun j hb => ha j (.inl (.inl (.inl (.inl hb)))),
    fun j hb => ha j (.inl (.inl (.inl (.inr hb)))),
    fun j hb => ha j (.inl (.inl (.inr hb))),
    fun j hb => ha j (.inl (.inr hb)),
    fun j => le_of_not_gt fun hb => ha j (.inr hb)⟩

end Papers.Paper01.Blocks
