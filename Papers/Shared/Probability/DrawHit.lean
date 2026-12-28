module

public import Papers.Shared.Probability.OrderedDraw
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}
  {m : ℕ} {d : Ω → Fin m → V} {S Z : Finset V} {P : ℝ}

/-- Availability and the step cap suffice for a single draw. -/
structure Controlled (p : Law Ω) (d : Ω → Fin m → V) (S : Finset V) (P : ℝ) : Prop where
  pos : 0 < P
  allowed : ∀ ω, 0 < p.mass ω → ∀ i, d ω i ∈ S
  cap : StepBound p d (fun j => 4 / ((j:ℝ)*P))

theorem Controlled.hit (h : Controlled p d S P) (hz : ((Z ∩ S).card : ℝ) ≤ 4*P)
    (i : Fin m) (y : Fin m → V) :
    p.prob (fun ω => d ω i ∈ Z ∧ Earlier i (d ω) y) ≤
      (16/(remain i : ℝ))*p.prob (fun ω => Earlier i (d ω) y) := by
  let H := fun ω => Earlier i (d ω) y
  have hj : (0:ℝ) < remain i := Nat.cast_pos.mpr (remain_pos i)
  have hp := h.pos
  by_cases hi : 3 ≤ remain i
  · have he : p.prob (fun ω => d ω i ∈ Z ∧ H ω) ≤
        p.prob (fun ω => ∃ x ∈ Z ∩ S, d ω i = x ∧ H ω) :=
      p.prob_mono fun ω hw ha => ⟨_,Finset.mem_inter.mpr
        ⟨ha.1,h.allowed ω hw i⟩,rfl,ha.2⟩
    apply he.trans
    apply (p.prob_exists (Z ∩ S) (fun x ω => d ω i = x ∧ H ω)).trans
    apply (Finset.sum_le_sum (fun x _ => (step_iff.mp h.cap) i hi y x)).trans
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (p.prob_nonneg H)
    rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hj hp) hj]
    linarith only [mul_le_mul_of_nonneg_right hz hj.le]
  have he : (remain i : ℝ) ≤ 2 := by exact_mod_cast (show remain i ≤ 2 by omega)
  apply (p.meet_le _ H).trans
  exact le_mul_of_one_le_left (p.prob_nonneg H) ((le_div_iff₀ hj).mpr (by linarith))

def hitExp (Z : Finset V) (n : ℕ) (y : Fin m → V) := Real.exp (hits Z n y : ℝ)

theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h : 1/2 ≤ Real.exp (-(1/2)) := by linarith only [Real.add_one_le_exp (-(1/2))]
  rw [Real.exp_neg,← one_div] at h
  have he := (le_div_iff₀ (Real.exp_pos _)).mp h
  have hl : Real.exp (1/2) ≤ 2 := by linarith only [he]
  have ht : Real.exp 1 = Real.exp (1/2)^2 := by
    rw [sq,← Real.exp_add]
    norm_num
  rw [ht]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hl 2).trans_eq (by norm_num)

theorem hitExp_next (Z : Finset V) (i : Fin m) (y : Fin m → V) :
    hitExp Z (i.val+1) y ≤ hitExp Z i.val y +
      3*(hitExp Z i.val y * flag (y i ∈ Z)) := by
  rw [hitExp,hits_next,Nat.cast_add,Real.exp_add]
  by_cases hh : y i ∈ Z
  · simp only [hh,ite_true,Nat.cast_one,flag,mul_one,hitExp]
    linarith only [mul_le_mul_of_nonneg_left exp_one_le_four
      (Real.exp_pos (hits Z i.val y : ℝ)).le]
  simp [hh,flag,hitExp]

end Papers.Shared.Draws
