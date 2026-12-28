module

public import Papers.Paper01.StructuralStatements
public import Papers.Paper01.StructuralBounds

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

variable {sBoth sMany : ℕ}

/-- Use the side carrying the average as H, independently of the degree ordering. -/
theorem packs_of_oriented_obstruction (h32 : BothAt sBoth) (h33 : ManyAt sMany)
    {n : ℕ} {V W : Type} [Fintype V] [Fintype W] (hV : Fintype.card V = n)
    (hW : Fintype.card W = n) {H : SimpleGraph V} {F : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel F.Adj] (w : ObstructionWitness n H F)
    (hd : 1 ≤ d H F) (hb : sBoth ≤ s H F) (hm : sMany ≤ s H F)
    (hp : delta (d H F) ≤ 1 / 2 ∧ delta (d H F) ≤ psi (d H F + 1) ^ 8)
    (hbec : D H * A F ≤ n + 1) : Packs H F := by
  have hn := (w.order_lt_of_delta_le_half hd hp.1).le
  obtain ⟨hδ, hψ⟩ := w.structural_deficit_bounds hd hbec hp.2
  rcases lt_or_ge (averageDeficit F) (3 * psi (s H F) ^ 8) with hF | hF
  · exact h32 n V W hV hW H F hb hbec hn hψ hF
  · exact h33 n V W hV hW H F hm hbec hn hδ hF

/-- A common degree threshold suffices since s = d + 1. -/
theorem largeDegreeBECAt_of_structural_bounds {dStar dParam : ℕ}
    (h31 : ObstructionAt dStar) (h32 : BothAt sBoth) (h33 : ManyAt sMany)
    (hpos : 0 < dParam)
    (hparam : ∀ k ≥ dParam, delta k ≤ 1 / 2 ∧ delta k ≤ psi (k + 1) ^ 8) :
    LargeDegreeBECAt (max (max dStar dParam) (max sBoth sMany)) := by
  intro n V W _ _ hV hW H F _ _ hD hbec
  simp only [max_le_iff] at hD
  have hd : 1 ≤ d H F := hpos.trans_le hD.1.2
  have hp := hparam (d H F) hD.1.2
  have hds : d H F ≤ s H F := by rw [s_eq_d_add_one]; exact Nat.le_succ _
  have hb := hD.2.1.trans hds
  have hm := hD.2.2.trans hds
  by_contra hnp
  apply hnp
  rcases h31 n V W hV hW H F hD.1.1 (d_mul_b_le_of_bec H F hbec) hnp with w | w
  · exact packs_of_oriented_obstruction h32 h33 hV hW w hd hb hm hp hbec
  · rw [d_comm H F] at hd hp
    rw [s_comm H F] at hb hm
    exact (packs_of_oriented_obstruction h32 h33 hW hV w hd hb hm hp
      ((Nat.mul_comm _ _).trans_le hbec)).symm

theorem largeDegreeBEC_of_structural_results
    (h31 : Lemma31) (h32 : Proposition32) (h33 : Proposition33) :
    LargeDegreeBEC := by
  obtain ⟨_, _, ho⟩ := h31
  obtain ⟨_, _, hb⟩ := h32
  obtain ⟨_, _, hm⟩ := h33
  obtain ⟨_, hpos, hp⟩ := exists_parameter_threshold
  exact ⟨_, largeDegreeBECAt_of_structural_bounds ho hb hm hpos hp⟩

end Papers.Paper01
