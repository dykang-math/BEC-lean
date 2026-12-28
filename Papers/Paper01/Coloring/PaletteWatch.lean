module

public import Papers.Paper01.Coloring.PaletteSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Draws

variable {I W V : Type*} [Fintype I] [Fintype W] {s L β : ℝ} {n : I → ℕ}
  {T : Finset (Finset W)} {Γ : SimpleGraph I} [DecidableRel Γ.Adj] {m : ℕ}
  {G : SimpleGraph W} [DecidableRel G.Adj] {A : Finset W}

/-- Embedding the original vertices allows the later addition of an auxiliary clique. -/
def watch (G : SimpleGraph W) [DecidableRel G.Adj] (e : W ↪ V)
    (T : Finset (Finset W)) (A : Finset W) : Watch V W :=
  ⟨T.image (fun Z => Z.map e), fun x => (G.neighborFinset x).map e, A⟩

/-- For a rare color, the protected vertices are covered by the already assigned
classes of adjacent colors. For all other draws there are no protected vertices. -/
def Protected (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (n : I → ℕ) (A : Finset W) :=
  A = ∅ ∨ ∃ (i : I) (C : I → Finset W), (∀ j, (C j).card ≤ n j) ∧
    A ⊆ (Γ.neighborFinset i).biUnion C

/-- Only the size and incidence hypotheses of the palette problem are needed here. -/
structure SmallClasses (s L β : ℝ) (Γ : SimpleGraph I) [DecidableRel Γ.Adj]
    (n : I → ℕ) (T : Finset (Finset W)) : Prop where
  colors : 0 < Fintype.card I
  total : ∑ i, n i = Fintype.card W
  two : 2 ≤ topSize n
  few : FewSmall β n
  divided : Divided s n Γ T
  nonempty : ∅ ∉ T
  mean : (Fintype.card W:ℝ) ≤ L*Fintype.card I

theorem SmallClasses.budget (h : SmallClasses s L β Γ n T) (hs : SmallScale s L β)
    (ha : Protected Γ n A) (hm : m ≤ topSize n) (G : SimpleGraph W) [DecidableRel G.Adj]
    (e : W ↪ V) : Budget (watch G e T A) s (Fintype.card I) m := by
  have hl := hs.large
  have he : (topSize n:ℝ) ≤ 3*s :=
    (h.few.max_le hs.beta (by have := h.two; omega) h.colors
      (by rw [h.total]; exact h.mean)).trans (by linarith [hs.slow])
  obtain ⟨ht,hg⟩ := h.divided.bounds hs h.nonempty h.mean
  refine ⟨Nat.cast_pos.mpr h.colors,((Nat.cast_le (α := ℝ)).mpr hm).trans he,
    h.mean.trans (mul_le_mul_of_nonneg_right (by linarith [hs.slow,hs.pos])
      (Nat.cast_nonneg _)), ?_,?_⟩
  · exact ((Nat.cast_le (α := ℝ)).mpr Finset.card_image_le).trans ht
  change (A.card:ℝ) ≤ 6*s^3
  rcases ha with rfl | ⟨i,C,hc,hi⟩
  · simp only [Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  have hj : A.card ≤ (Γ.degree i) * topSize n := by
    apply ((Finset.card_le_card hi).trans Finset.card_biUnion_le).trans
    apply (Finset.sum_le_sum (fun j _ => (hc j).trans
      (Finset.le_sup (f := n) (Finset.mem_univ j)))).trans
    rw [Finset.sum_const,smul_eq_mul,Γ.card_neighborFinset_eq_degree]
    exact le_rfl
  have hu := (Nat.cast_le (α := ℝ)).mpr hj
  rw [Nat.cast_mul] at hu
  refine hu.trans ((mul_le_mul (hg i) he (Nat.cast_nonneg _) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end Papers.Paper01.Coloring
