module

public import Papers.Shared.Probability.FailureRisk
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {E F : Ω → Prop}
  {f g : Ω → ℝ} {ε r a b : ℝ} {t : ℕ}

variable {s K P : ℝ} {m : ℕ} {w : Watch V I} {S : Finset V}
  {d : Ω → Fin m → V}

/-- Uniform in K, even when there are far more vertices than any power of s. -/
theorem risk_start (hs : 8 ≤ s) (hl : 384 ≤ Real.log s)
    (hn : (Fintype.card I:ℝ) ≤ s*K) (ht : (t:ℝ) ≤ K) :
    risk s K t (fun _ : I => 0) < 1/2 := by
  let A := barrier s K
  have h0 : 1 ≤ A := le_max_left ..
  have h1 : (s^8)⁻¹*K ≤ A := le_max_right ..
  have hp : 1 ≤ s := by linarith
  have hq : 0 < s := by linarith
  have ha : 0 < A := zero_lt_one.trans_le h0
  have hx : (s^12)⁻¹*t ≤ A :=
    (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by decide : 8 ≤ 12)))
      ht (Nat.cast_nonneg _) (by positivity)).trans h1
  have hu : (Fintype.card I:ℝ) ≤ Real.exp (9*Real.log s + A) := by
    rw [Real.exp_add,show 9 * Real.log s = ((9:ℕ):ℝ)*Real.log s by norm_num,
      Real.exp_nat_mul,Real.exp_log hq,pow_succ',mul_assoc]
    apply hn.trans
    apply mul_le_mul_of_nonneg_left _ hq.le
    rw [← inv_mul_le_iff₀ (by positivity)]
    exact h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [risk,potential]
  simp only [strike,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  rw [← Real.exp_add]
  apply lt_of_le_of_lt (b := Real.exp (-2))
  · rw [Real.exp_le_exp]
    change 9*Real.log s + A + (32*Real.log s*(0-A) + 4*(s^12)⁻¹*t) ≤ -2
    linarith only [hx,h0,mul_le_mul_of_nonneg_right hl ha.le,
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ Real.log s by linarith)]
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp 2))

variable [Fintype V]

theorem Controlled.manage (h : Controlled p d S P) (hb : Budget w s K m)
    (hw : Light w S P) (hs : 8 ≤ s) (hl : 384 ≤ Real.log s)
    (u : I → ℕ) {g : Ω → ℝ} {b : ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (hav : p.avg g ≤ (1-(s^12)⁻¹)*b)
    (hi : risk s K (t+1) u + b < 1) :
    ∃ ω, 0 < p.mass ω ∧ w.passes s K (d ω) ∧
      risk s K t (tally u (w.failures s (d ω))) + g ω < 1 := by
  obtain ⟨hf,hp⟩ := h.pass_bound hb hw hs hl
  refine Law.choose_two hp ((tolerance hs).trans_lt (by norm_num))
    (fun _ => potential_nonneg ..) hg (Law.risk_step hs hl u ?_) hav hi
  intro i
  apply le_trans _ (hf i)
  exact p.prob_mono (fun _ _ h => (Finset.mem_filter.mp h).2)

theorem Controlled.select (h : Controlled p d S P) (hb : Budget w s K m)
    (hw : Light w S P) (hs : 8 ≤ s) (hl : 384 ≤ Real.log s)
    {u : I → ℕ} (hi : risk s K (t+1) u < 1) :
    ∃ ω, 0 < p.mass ω ∧ w.passes s K (d ω) ∧
      risk s K t (tally u (w.failures s (d ω))) < 1 := by
  simpa only [add_zero] using h.manage hb hw hs hl u (g := fun _ => 0) (b := 0)
    (fun _ => le_rfl) (by rw [p.avg_const,mul_zero]) (by rwa [add_zero])

end Papers.Shared.Draws
