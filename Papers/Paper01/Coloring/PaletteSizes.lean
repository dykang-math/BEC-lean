module

public import Papers.Paper01.Coloring.PaletteScale
public import Papers.Shared.Probability.DrawBudget
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Draws

variable {I W : Type*} [Fintype I] {s L β : ℝ} {n : I → ℕ}

def topSize (n : I → ℕ) := Finset.univ.sup n

def FewSmall (β : ℝ) (n : I → ℕ) :=
  ((Finset.univ.filter fun i => n i + 1 < topSize n).card : ℝ) ≤ β*Fintype.card I

theorem FewSmall.lower (h : FewSmall β n) (hm : 1 ≤ topSize n) :
    (1-β)*Fintype.card I*((topSize n:ℝ)-1) ≤ (∑ i, n i : ℕ) := by
  let A := Finset.univ.filter fun i => ¬ n i + 1 < topSize n
  have hc : (1-β)*Fintype.card I ≤ (A.card : ℝ) := by
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => n i + 1 < topSize n)
    rw [Finset.card_univ] at he
    have hj := congrArg Nat.cast (α := ℕ) (β := ℝ) he
    rw [Nat.cast_add] at hj
    unfold FewSmall at h
    dsimp [A]
    linarith
  apply (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (by exact_mod_cast hm))).trans
  have he : A.card * (topSize n-1) ≤ ∑ i, n i := by
    rw [← smul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg (s := A) (f := n) (fun _ => Nat.zero_le _))
    exact Finset.sum_le_sum (fun i hi => by
      have hh : ¬n i + 1 < topSize n := (Finset.mem_filter.mp hi).2
      omega)
  simpa only [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr he

theorem FewSmall.max_le (h : FewSmall β n) (hb : β ≤ 1/2) (hm : 1 ≤ topSize n)
    (hk : 0 < Fintype.card I)
    (ha : ((∑ i, n i : ℕ) : ℝ) ≤ L*Fintype.card I) :
    (topSize n:ℝ) ≤ 2*L+1 := by
  have hp : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr hk
  have he := (h.lower hm).trans ha
  have hc : (1-β)*((topSize n:ℝ)-1) ≤ L := by
    rw [mul_right_comm] at he
    exact le_of_mul_le_mul_right he hp
  have hu : (1:ℝ) ≤ topSize n := by exact_mod_cast hm
  nlinarith only [hc,hb,hu]

variable [Fintype W] {T : Finset (Finset W)} {Γ : SimpleGraph I} [DecidableRel Γ.Adj]

/-- Alternative budgets for the two orientations of the packing problem. -/
def Divided (s : ℝ) (n : I → ℕ) (Γ : SimpleGraph I) [DecidableRel Γ.Adj]
    (T : Finset (Finset W)) :=
  ((Fintype.card I : ℝ) ≤ 2*s ∧
    ∀ x, ((T.filter fun Z => x ∈ Z).card : ℝ) ≤ 4*s) ∨
  ((topSize n:ℝ) ≤ 2*s ∧ (Γ.maxDegree:ℝ) ≤ 2*s^2 ∧ (T.card:ℝ) ≤ s^3)

theorem Divided.bounds (h : Divided s n Γ T) (hs : SmallScale s L β) (ht : ∅ ∉ T)
    (hu : (Fintype.card W:ℝ) ≤ L*Fintype.card I) :
    (T.card:ℝ) ≤ s^3 ∧ ∀ i, (Γ.degree i:ℝ) ≤ 2*s^2 := by
  rcases h with ⟨hk,ho⟩|⟨_,hg,hz⟩
  · have hl := hs.large
    have hp : 0 ≤ s := by linarith
    refine ⟨?_,fun i => ?_⟩
    · let f := fun x : W => T.filter fun Z => x ∈ Z
      have hm : T ⊆ Finset.univ.biUnion f := by
        intro Z hZ
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr
          (show Z ≠ ∅ from fun he => ht (he ▸ hZ))
        exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hZ,hx⟩⟩
      have hc := (Nat.cast_le (α := ℝ)).mpr
        ((Finset.card_le_card hm).trans Finset.card_biUnion_le)
      rw [Nat.cast_sum] at hc
      apply hc.trans
      apply (Finset.sum_le_sum (fun x _ => ho x)).trans
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      apply (mul_le_mul_of_nonneg_right
        (hu.trans (mul_le_mul_of_nonneg_left hk hs.pos.le)) (by positivity : 0 ≤ 4*s)).trans
      linarith only [mul_le_mul_of_nonneg_right hs.slow (sq_nonneg s)]
    apply ((Nat.cast_le (α := ℝ)).mpr (SimpleGraph.degree_lt_card_verts (G := Γ) i).le).trans
    exact hk.trans (by nlinarith only [hl])
  exact ⟨hz,fun i => ((Nat.cast_le (α := ℝ)).mpr (Γ.degree_le_maxDegree i)).trans hg⟩

end Papers.Paper01.Coloring
