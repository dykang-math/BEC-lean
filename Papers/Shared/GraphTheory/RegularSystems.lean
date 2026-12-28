module

public import Papers.Shared.GraphTheory.RegularCleanup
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

/-- Each remaining part has few irregular partners. Only the coverage
    error and the row bound depend on η. -/
structure System (G : SimpleGraph W) [DecidableRel G.Adj] (B : I → Finset W)
    (c : ℕ) (ε η : ℝ) : Prop where
  pos : 0 < c
  disjoint : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  size : ∀ i, c ≤ (B i).card ∧ (B i).card ≤ c+1
  cover : (Fintype.card W:ℝ) ≤ (1+η)*Fintype.card I*c
  row : ∀ i, ((badRow G B ε i).card:ℝ) ≤ η*Fintype.card I

theorem coverage_loss (hα : 0 < α) (hα' : α ≤ 1/4) (hη : 4*α ≤ η)
    (hc : 1 ≤ α*c) (hm : (m:ℝ) ≤ (1+2*α)*k) (hn : n ≤ m*(c+1)) :
    (n:ℝ) ≤ (1+η)*k*c := by
  have h₁ : (c:ℝ)+1 ≤ (1+α)*c := by linarith
  have h₂ : (1+2*α)*(1+α) ≤ 1+η := by
    linarith only [hη,hα,mul_le_mul_of_nonneg_right hα' hα.le]
  calc
    (n:ℝ) ≤ m*((c:ℝ)+1) := by exact_mod_cast hn
    _ ≤ ((1+2*α)*k)*((1+α)*c) := mul_le_mul hm h₁ (by positivity) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (k:ℝ)*c by positivity)]

theorem cleaned_system (hP : P.IsUniform G ε) (hq : P.IsEquipartition)
    (hp : 0 < P.parts.card)
    (hε : 0 < ε) (hα : 0 < α) (hα' : α ≤ 1/4) (h : ε ≤ α^2)
    (hη : 4*α ≤ η) (hle : ε ≤ p) (hc : c = Fintype.card W/P.parts.card)
    (h₁ : 0 < c) (h₂ : 1 ≤ α*c) :
    System G (fun i : ↥(cleaned P G ε α) => i.val) c p η := by
  obtain ⟨ht,ht'⟩ := cleaned_bounds hP hp hε hα hα' h
  refine ⟨h₁,fun i j hne => P.disjoint (Finset.mem_filter.mp i.property).1
    (Finset.mem_filter.mp j.property).1 (fun he => hne (Subtype.ext he)),?_,?_,?_⟩
  · intro i
    have ha := hq.card_parts_eq_average (Finset.mem_filter.mp i.property).1
    rw [Finset.card_univ,← hc] at ha
    omega
  · rw [Fintype.card_coe]
    apply coverage_loss hα hα' hη h₂ ht'
    rw [hc]
    exact (Nat.lt_mul_div_succ _ hp).le
  intro i
  apply (cleaned_bad hle i).trans
  rw [Fintype.card_coe]
  have hj : (P.parts.card:ℝ) ≤ 2*(cleaned P G ε α).card := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left hj hα.le,mul_le_mul_of_nonneg_right
    (show 2*α ≤ η by linarith) (Nat.cast_nonneg (α:=ℝ) (cleaned P G ε α).card)]

end Papers.Shared.Regular
