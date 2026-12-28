module

public import Papers.Shared.GraphTheory.RegularSystems
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

open Finpartition
variable {W I : Type} [Fintype W] [Fintype I]
  {G : SimpleGraph W} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset W)}
  {A B S T : Finset W} {n k m c K L : ℕ} {ε η α p : ℝ}

theorem System.total {U : I → Finset W} (s : System G U c ε η) :
    Fintype.card I * c ≤ Fintype.card W := by
  have hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint U :=
    fun _ _ _ _ h => s.disjoint _ _ h
  have hh := Finset.card_le_univ (Finset.univ.biUnion U)
  rw [Finset.card_biUnion hd] at hh
  exact le_trans (by simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (s.size i).1)) hh

/-- A local version of regularity. The bound on the number of parts is
    fixed before the required minimum part size. -/
theorem local_regularity (hε : 0 < ε) (hη : 0 < η) (L : ℕ) :
    ∃ K : ℕ, ∀ C : ℕ, ∃ N : ℕ, ∀ (W : Type) [Fintype W],
    ∀ (G : SimpleGraph W) [DecidableRel G.Adj], N ≤ Fintype.card W →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (U : I → Finset W) (c : ℕ),
        L ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧ C ≤ c ∧ System G U c ε η := by
  let α := min (η/4) (1/4)
  let β := min ε (α^2)
  have hα : 0 < α := by unfold α;positivity
  have hβ : 0 < β := by unfold β;positivity
  have hα' : α ≤ 1/4 := min_le_right _ _
  have h₁ : 4*α ≤ η := by linarith only [show α ≤ η/4 from min_le_left _ _]
  let K := SzemerediRegularity.bound β (2*L+1)
  obtain ⟨D,hD⟩ := exists_nat_ge (1/α)
  refine ⟨K,fun C => ⟨2*L+1+(C+D+1)*K,?_⟩⟩
  intro W _ G _ hn
  obtain ⟨P,hP,hl,hu,hq⟩ := szemeredi_regularity G hβ
    (show 2*L+1 ≤ Fintype.card W by omega)
  change P.parts.card ≤ K at hu
  let c := Fintype.card W/P.parts.card
  have hp : 0 < P.parts.card := by omega
  have hc : C+D+1 ≤ c := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left _ hu).trans (by omega))
  have h₂ : 1 ≤ α*c := by
    rw [mul_comm,← div_le_iff₀ hα]
    exact hD.trans (Nat.cast_le.mpr (by omega))
  let Q := cleaned P G β α
  have ht : P.parts.card ≤ 2*Q.card :=
    (cleaned_bounds hq hp hβ hα hα' (min_le_right _ _)).1
  have he : Q.card ≤ K := (Finset.card_filter_le _ _).trans hu
  have hi : Nonempty (↥Q) := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe];omega)
  refine ⟨↥Q,inferInstance,hi,Subtype.val,c,?_,?_,by omega,?_⟩
  · rw [Fintype.card_coe];omega
  · rwa [Fintype.card_coe]
  exact cleaned_system hq hP hp hβ hα hα' (min_le_right _ _) h₁ (min_le_left _ _) rfl
    (by omega) h₂

end Papers.Shared.Regular
