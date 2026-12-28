module

public import Papers.Shared.Probability.DrawRemoval

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x v : V} {W S Z : Finset V} {m j h k : ℕ} {b : ℕ → ℝ} {r : ℝ}

theorem first_inclusion {I : Type*} [Fintype I] (p : Law I) (v : I → V)
    (q : I → Law (Fin j → V)) (hq : ∀ i, Valid G (W \ zone G (v i)) b (q i)) (x : V) :
    inclusion (firstThen p v q) x =
      p.prob (fun i => v i = x) + p.avg (fun i => inclusion (q i) x) := by
  rw [inclusion,firstThen_prob]
  change _ = p.avg (fun i => flag (v i = x)) + _
  rw [← p.avg_add]
  apply p.avg_congr
  intro i _
  by_cases he : v i = x
  · have hn : x ∉ W \ zone G (v i) := by simp [mem_zone,he]
    rw [(hq i).outside hn,add_zero,show flag (v i = x) = 1 by simp [flag,he]]
    exact (q i).prob_of_all (fun _ _ => chosen_prepend.mpr (Or.inl he))
  simp only [chosen_prepend,he,false_or,show flag False = 0 by simp [flag],zero_add]
  rfl

theorem valid_firstThen {I : Type*} [Fintype I] (p : Law I) (v : I → V)
    (q : I → Law (Fin j → V)) (hq : ∀ i, Valid G (W \ zone G (v i)) b (q i))
    (hv : ∀ i, v i ∈ W) (hp : ∀ x, p.prob (fun i => v i = x) ≤ b (j+1)) :
    Valid G W b (firstThen p v q) := by
  refine ⟨?_,step_firstThen hp (fun i => (hq i).cap)⟩
  intro w hw
  obtain ⟨i,_,hi⟩ := Law.mix_support hw
  obtain ⟨t,ht,rfl⟩ := Law.push_support hi
  exact ((hq i).clean t ht).cons (hv i) (Finset.Subset.refl _)

/-- Avoid Z in the first choice. Inside and outside Z the final inclusion
probabilities are bounded on opposite sides of the target. -/
theorem biased_draw (hz : Z ⊆ W) (hk : 0 < k) (hle : k ≤ Z.card)
    (hc : ∀ x ∈ W, (zone G x).card ≤ k) (hr : 0 ≤ r)
    (ha : Available G W b j (W.card-Z.card) r) (hn : Z.card < W.card)
    (hb : ((↑(W.card-Z.card):ℝ))⁻¹ ≤ b (j+1)) :
    ∃ q : Law (Fin (j+1) → V), Valid G W b q ∧
      (∀ x ∈ Z, inclusion q x ≤ r * (k/Z.card)) ∧
      (∀ x ∈ W \ Z, (↑(W.card-Z.card):ℝ)⁻¹ + r * (1 - k/(↑(W.card-Z.card):ℝ)) ≤
        inclusion q x) := by
  let U := W \ Z
  have he : U.card = W.card-Z.card := Finset.card_sdiff_of_subset hz
  have hu : 0 < U.card := he.symm ▸ Nat.sub_pos_of_lt hn
  let p := flat hu
  let v := fun i : ↥U => i.val
  have hv (i) : v i ∈ W := (Finset.mem_sdiff.mp i.property).1
  choose q hq hlo hhi using fun i => thin_tail hz hk hle (hc _ (hv i)) hr ha
  rw [← he] at hb ⊢
  have hp (x) : p.prob (fun i => v i = x) ≤ b (j+1) := by
    by_cases hx : x ∈ U
    · exact (flat_point hu hx).trans_le hb
    exact (p.prob_of_none (E := fun i => v i = x) (fun i _ h => hx (h ▸ (show v i ∈ U from i.property)))).trans_le
      ((inv_nonneg.mpr (Nat.cast_nonneg _)).trans hb)
  refine ⟨firstThen p v q,valid_firstThen p v q hq hv hp,?_,?_⟩
  · intro x hx
    rw [first_inclusion p v q hq, p.prob_of_none (E := fun i => v i = x) (fun i _ hh =>
      (Finset.mem_sdiff.mp i.property).2 (show v i ∈ Z from hh.symm ▸ hx)),zero_add]
    exact (p.avg_mono (fun i _ => hlo i x hx)).trans_eq (p.avg_const _)
  intro x hx
  rw [first_inclusion p v q hq,flat_point hu (show x ∈ U from hx)]
  apply add_le_add le_rfl
  have hh : 1 - k/(U.card:ℝ) ≤ p.prob (fun i => v i ∉ zone G x) :=
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hc _ (Finset.mem_sdiff.mp hx).1)) (Nat.cast_nonneg U.card)) _).trans
      (flat_avoid hu (zone G x))
  apply (mul_le_mul_of_nonneg_left hh hr).trans
  rw [Law.prob,← p.avg_mul]
  apply p.avg_mono
  intro i _
  by_cases hi : v i ∈ zone G x
  · simpa [flag,hi,inclusion] using (q i).prob_nonneg (chosen x)
  rw [hhi i x hx (mt zone_comm.mp hi)]
  simp [flag,hi]

end Papers.Shared.Draws
