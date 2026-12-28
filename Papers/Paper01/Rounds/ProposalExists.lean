module

public import Papers.Paper01.Rounds.ProposalRate

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

theorem Load.rates (h : Load D w) (S : Finset I) :
    ∃ r : I → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, r i ≤ 2*θ*w i) ∧
      ∀ i ∈ S, r i = θ * w i / preceding D r i := by
  induction S using Finset.induction_on_max with
  | empty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun i =>
      mul_nonneg (mul_nonneg (by norm_num) theta_pos.le) (h.nonneg i), by simp⟩
  | insert i S hs ih =>
    obtain ⟨r,hlo,hup,hform⟩ := ih
    let a := θ*w i / preceding D r i
    let t := Function.update r i a
    have hd := h.denominator i hlo (fun k _ => hup k)
    have he (j : I) (hj : j ≤ i) : preceding D t j = preceding D r j := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hn : k ≠ i := ((Finset.mem_filter.mp hk).2.trans_le hj).ne
      simp only [t,Function.update_of_ne hn]
    refine ⟨t,?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [show t i = a from Function.update_self ..]
        exact div_nonneg (mul_nonneg theta_pos.le (h.nonneg i))
          ((by norm_num : (0:ℝ) ≤ 1/2).trans hd)
      simpa only [t,Function.update_of_ne hj] using hlo j
    · intro j
      by_cases hj : j = i
      · subst j
        rw [show t i = a from Function.update_self ..]
        exact proposal_bound (h.nonneg i) hd
      simpa only [t,Function.update_of_ne hj] using hup j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [he _ le_rfl]
        exact Function.update_self ..
      rw [he _ (hs j hj).le, show t j = r j from Function.update_of_ne (hs j hj).ne ..]
      exact hform _ hj

variable [Fintype I]

theorem Load.exists_round (h : Load D w) : ∃ p, Round D w p := by
  obtain ⟨r,hl,hu,hf⟩ := h.rates Finset.univ
  exact ⟨⟨r,hl,fun i => (hu i).trans (h.rate_lt i).le⟩,h,fun i => hf i (Finset.mem_univ i)⟩

theorem Round.expected (h : Round D w p) (i : I) :
    p.avg (fun x => chosen D x i) = θ * w i := by
  simp only [chosen,wins_restricts]
  rw [p.restricts_prob,Finset.prod_insert (not_earlier D i),← h.target i]
  congr 1
  · simp [Bias.bit]
  exact Finset.prod_congr rfl fun k hk => by simp [Bias.bit,(Finset.mem_filter.mp hk).2.ne]

end Papers.Paper01.Rounds
