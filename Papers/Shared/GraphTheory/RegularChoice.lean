module

public import Papers.Shared.GraphTheory.CandidateGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

variable {G : SimpleGraph W} [DecidableRel G.Adj] {b : ℝ}

theorem total_fee (h : G.IsUniform ε A B) (hc : C y ⊆ B)
    (ha : (A.card:ℝ) ≤ 2*c) (hb : (B.card:ℝ) ≤ 2*c) (hf : (F.card:ℝ) ≤ 2*c) :
    ∑ v ∈ A, fee G (density G A B) c F C y v ≤ 24*ε*(c:ℝ)^3 := by
  have hε := h.pos
  have hs (T : Finset W) (ht : T ⊆ B) :
      ∑ v ∈ A, |discrepancy G (density G A B) T v| ≤ 8*ε*(c:ℝ)^2 := by
    apply (uniform_rows h ht).trans
    apply le_trans (b := 2*ε*(2*c)*(2*c))
    · gcongr
    exact le_of_eq (by ring)
  unfold fee
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
  have hu := Finset.sum_le_sum (s := F) fun z _ => hs (C y ∩ C z) (Finset.inter_subset_left.trans hc)
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have he := hu.trans (mul_le_mul_of_nonneg_right hf (by positivity))
  linarith only [he,mul_le_mul_of_nonneg_left (hs _ hc) (Nat.cast_nonneg (α:=ℝ) c)]

/-- Choose a single target that controls every affected row. Each row
    uses a different regular pair and a different set of other rows. -/
theorem regular_choice (A : Finset W) (U : V → Finset W) (F : V → Finset V)
    (X : Finset V) (hx : X.card ≤ d) (C : V → Finset W)
    (hu : ∀ y ∈ X, G.IsUniform ε A (U y))
    (hsub : ∀ y ∈ X, C y ⊆ U y)
    (ha : (A.card:ℝ) ≤ 2*c) (hb : ∀ y ∈ X, ((U y).card:ℝ) ≤ 2*c)
    (hf : ∀ y ∈ X, ((F y).card:ℝ) ≤ 2*c)
    (hs : S ⊆ A) (hs' : τ*c ≤ (S.card:ℝ)) (hc : 0 < c)
    (hτ : 0 < τ) (hε : 0 < ε) (hζ : 0 < ζ) (he : 24*d*ε ≤ τ*ζ) :
    ∃ v ∈ S, ∀ y ∈ X, fee G (density G A (U y)) c (F y) C y v ≤ ζ*(c:ℝ)^2 := by
  let cost (y : V) := fee G (density G A (U y)) c (F y) C y
  have hn : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (show 0 < (S.card:ℝ) from (by positivity : 0 < τ*c).trans_le hs'))
  have h : ∑ v ∈ S, ∑ y ∈ X, cost y v ≤ ∑ _v ∈ S, ζ*(c:ℝ)^2 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => fee_nonneg _ _ _ _ _ _ _)).trans
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (s := X) fun y hy => total_fee (hu y hy) (hsub y hy)
      ha (hb y hy) (hf y hy)).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (c:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ ζ*(c:ℝ)^2 by positivity)]
  obtain ⟨v,hv,hv'⟩ := Finset.exists_le_of_sum_le hn h
  exact ⟨v,hv,fun y hy => (Finset.single_le_sum (f := fun x => cost x v)
    (fun _ _ => fee_nonneg _ _ _ _ _ _ _) hy).trans hv'⟩

end Papers.Shared.Regular
