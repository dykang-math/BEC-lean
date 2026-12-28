module

public import Papers.Shared.Probability.BiasedDraw
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x v : V} {W S Z : Finset V} {m j h k : ℕ} {b : ℕ → ℝ} {r : ℝ}

theorem compensate {M H K J t : ℝ} (hm : 0 < M) (hh : 0 < H)
    (ha : (M+H)*r = J+1) (hb : M*t = J) (hc : K*t ≤ H*r) :
    t * (K/H) ≤ r ∧ r ≤ M⁻¹ + t*(1-K/M) := by
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hh,mul_comm,mul_comm r]
    exact hc
  apply le_of_mul_le_mul_left _ hm
  rw [mul_add,mul_inv_cancel₀ hm.ne',mul_left_comm M t,mul_sub,mul_one,
    mul_div_cancel₀ _ hm.ne']
  linarith

theorem fair_step {t : ℝ} (hk : 0 < k) (hle : k ≤ h) (hn : h < W.card)
    (hc : ∀ x ∈ W, (zone G x).card ≤ k) (ht : 0 ≤ t)
    (ha : Available G W b j (W.card-h) t) (hb : (↑(W.card-h):ℝ)⁻¹ ≤ b (j+1))
    (hr : W.card*r = (j:ℝ)+1) (hj : (↑(W.card-h):ℝ)*t = j) (hh : k*t ≤ h*r) :
    ∃ p : Law (Fin (j+1) → V), Fair G W b r p := by
  have hz (Z : ↥(W.powersetCard h)) : Z.val ⊆ W ∧ Z.val.card = h :=
    Finset.mem_powersetCard.mp Z.property
  have hi : (↑(W.card-h):ℝ) + (h:ℝ) = W.card := by exact_mod_cast Nat.sub_add_cancel hn.le
  obtain ⟨hl,hu⟩ := compensate (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn))
    (Nat.cast_pos.mpr (hk.trans_le hle)) (by rw [hi]; exact hr) hj hh
  have he (Z : ↥(W.powersetCard h)) :
      ∃ q : Law (Fin (j+1) → V), Valid G W b q ∧ (∀ x ∈ Z.val, inclusion q x ≤ r) ∧
        (∀ x ∈ W, x ∉ Z.val → r ≤ inclusion q x) := by
    obtain ⟨hs,hd⟩ := hz Z
    obtain ⟨q,hq,ho,hp⟩ := biased_draw hs hk (hd.symm ▸ hle)
      hc ht (by rw [hd]; exact ha) (hd.symm ▸ hn) (by rw [hd]; exact hb)
    rw [hd] at ho hp
    exact ⟨q,hq,fun x hx => (ho x hx).trans hl,
      fun x hx hxz => hu.trans (hp x (Finset.mem_sdiff.mpr ⟨hx,hxz⟩))⟩
  choose q hv hlo hhi using he
  obtain ⟨p,hp⟩ := equalize (hk.trans_le hle) hn.le (fun Z => inclusion (q Z)) r
    (fun Z => by rw [(hv Z).total,hr,Nat.cast_add,Nat.cast_one]) hlo hhi
  exact ⟨p.mix q, Valid.mix hv p, fun x hx => (p.mix_prob q (chosen x)).trans (hp x hx)⟩

end Papers.Shared.Draws
