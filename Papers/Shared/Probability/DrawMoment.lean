module

public import Papers.Shared.Probability.DrawHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}
  {m : ℕ} {d : Ω → Fin m → V} {S Z : Finset V} {P : ℝ}

def hitMoment (p : Law Ω) (d : Ω → Fin m → V) (Z : Finset V) (n : ℕ) :=
  p.avg (fun ω => hitExp Z n (d ω))

theorem hitMoment_nonneg (p : Law Ω) (d : Ω → Fin m → V) (Z : Finset V) (n : ℕ) :
    0 ≤ hitMoment p d Z n :=
  (p.avg_const 0).symm.le.trans (p.avg_mono (fun _ _ => (Real.exp_pos _).le))

theorem Controlled.moment_step [Fintype V] (h : Controlled p d S P)
    (hz : ((Z ∩ S).card : ℝ) ≤ 4*P) (i : Fin m) :
    hitMoment p d Z (i.val+1) ≤ (1+48/(remain i : ℝ))*hitMoment p d Z i.val := by
  let f := fun ω => hitExp Z i.val (d ω)
  have he := earlier_charge (d := d) (i := i) (f := f) (E := fun ω => d ω i ∈ Z)
    (fun _ => (Real.exp_pos _).le)
    (fun ω τ ht => by simp only [f,hitExp,hits_earlier Z ht]) (h.hit hz i)
  unfold hitMoment
  apply le_trans (p.avg_mono (fun ω _ => hitExp_next Z i (d ω)))
  rw [p.avg_add,p.avg_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))).trans_eq
  change p.avg f + 3 * (16/(remain i : ℝ) * p.avg f) = (1+48/(remain i : ℝ)) * p.avg f
  ring

theorem step_ratio {j : ℝ} (hj : 0 < j) :
    (1 + 48/j)*j^48 ≤ (j+1)^48 := by
  have ht := one_add_mul_le_pow (show -(2:ℝ) ≤ j⁻¹ by
    linarith only [inv_pos.mpr hj]) 48
  norm_num only [Nat.cast_ofNat] at ht
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_right ht (pow_pos hj _).le).trans_eq
  rw [← mul_pow,add_mul,one_mul,inv_mul_cancel₀ hj.ne']

/-- The unused factors telescope, avoiding any harmonic-series estimate. -/
theorem Controlled.moment_budget [Fintype V] (h : Controlled p d S P)
    (hz : ((Z ∩ S).card : ℝ) ≤ 4*P) (n : ℕ) (hn : n ≤ m) :
    hitMoment p d Z n * ((↑(m-n) : ℝ)+1)^48 ≤ ((m:ℝ)+1)^48 := by
  induction n with
  | zero => simp [hitMoment,hitExp,hits_zero,p.avg_const]
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    have he : (↑(m-(n+1)) : ℝ) + 1 = (remain i : ℝ) := by
      exact_mod_cast (show m-(n+1)+1 = remain i by change _ = m-n; omega)
    have hj : (0:ℝ) < remain i := Nat.cast_pos.mpr (remain_pos i)
    rw [he]
    apply (mul_le_mul_of_nonneg_right (h.moment_step hz i) (pow_pos hj _).le).trans
    rw [mul_comm (1+48/(remain i : ℝ)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step_ratio hj) (hitMoment_nonneg ..)).trans
      (ih (Nat.le_of_succ_le hn))

theorem Controlled.moment [Fintype V] (h : Controlled p d S P)
    (hz : ((Z ∩ S).card : ℝ) ≤ 4*P) : hitMoment p d Z m ≤ ((m:ℝ)+1)^48 := by
  simpa using h.moment_budget hz m le_rfl

end Papers.Shared.Draws
