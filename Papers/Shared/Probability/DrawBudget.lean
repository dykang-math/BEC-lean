module

public import Papers.Shared.Probability.DrawPassing
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}
  {m : ℕ} {d : Ω → Fin m → V} {S Z : Finset V} {P : ℝ} {W : Type*} [Fintype W] [Fintype V] {s K : ℝ} {w : Watch V W}

/-- The test and vertex budgets needed for one draw. -/
structure Budget (w : Watch V W) (s K : ℝ) (m : ℕ) : Prop where
  colors : 0 < K
  length : (m:ℝ) ≤ 3*s
  order : (Fintype.card W : ℝ) ≤ s*K
  tests : (w.tests.card : ℝ) ≤ s^3
  marked : (w.marked.card : ℝ) ≤ 6*s^3

structure Light (w : Watch V W) (S : Finset V) (P : ℝ) : Prop where
  tests : ∀ Z ∈ w.tests, ((Z ∩ S).card : ℝ) ≤ 4*P
  neighbors : ∀ x, (((w.nbr x) ∩ S).card : ℝ) ≤ 4*P

omit [Fintype V] in
theorem Budget.cost (h : Budget w s K m) (hs : 8 ≤ s) :
    (w.tests.card + s^8 * Fintype.card W / K + w.marked.card : ℝ) ≤ s^10 := by
  have hp : 1 ≤ s := by linarith
  have hv : s^8 * Fintype.card W / K ≤ s^9 := by
    rw [div_le_iff₀ h.colors,pow_succ s 8, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.order (pow_nonneg (by linarith) _)
  have hl : s^3 ≤ s^9 := pow_le_pow_right₀ hp (by decide)
  rw [pow_succ s 9]
  linarith only [h.tests,h.marked,hv,hl,
    mul_le_mul_of_nonneg_right hs (pow_nonneg (zero_le_one.trans hp) 9)]

theorem Controlled.pass_bound (h : Controlled p d S P) (hb : Budget w s K m)
    (hw : Light w S P) (hs : 8 ≤ s) (hl : 384 ≤ Real.log s) :
    (∀ x, p.prob (fun ω => fails s (w.nbr x) (d ω)) ≤ rareBound s) ∧
      p.prob (fun ω => ¬ w.passes s K (d ω)) ≤ (s^12)⁻¹ := by
  have hp : 0 < s := by linarith
  have hm : (m:ℝ)+1 ≤ s^2 := by nlinarith only [hb.length,hs]
  have hn := fun x => h.tail (hw.neighbors x) hp hl hm
  have ht := fun Z hz => h.tail (hw.tests Z hz) hp hl hm
  exact ⟨hn,(Watch.miss hp hb.colors hn ht).trans
    ((mul_le_mul_of_nonneg_right (hb.cost hs) (Real.exp_pos _).le).trans
      (rareBound_small hp hl))⟩

end Papers.Shared.Draws
