module

public import Papers.Paper01.Coloring.DrawRemovals
public import Papers.Shared.Probability.FairPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Draws

variable {R Q e u w : ℝ} {m j k h : ℕ}

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W : Finset V}

def nextCap (Q : ℝ) (i : ℕ) := 2/((i:ℝ)*Q)

theorem Track.endgame (ht : Track e k 2 W.card u) (hc : Constants Q e k)
    (hd : ∀ x, (zone G x).card ≤ k) (hω : (G.cliqueNum:ℝ) ≤ Q-8*e) :
    ∃ p : Law (Fin 2 → V), Fair G W (nextCap Q) u⁻¹ p := by
  have hp := (ht.lower hc).1
  have he := ht.size
  norm_num at he
  have hw : 0 < (W.card:ℝ) := by linarith
  refine fair_pair (Nat.cast_pos.mp hw) (fun x _ => ?_) ?_
  · apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith only [ht.gap,hc.lo,hc.error,hω,he,(Nat.cast_le (α := ℝ)).mpr (hd x)]
  rw [he,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

theorem Track.draw (hc : Constants Q e k) (hd : ∀ x, (zone G x).card ≤ k)
    (hω : (G.cliqueNum:ℝ) ≤ Q-8*e) (ht : Track e k j W.card u) :
    ∃ p : Law (Fin j → V), Fair G W (nextCap Q) u⁻¹ p := by
  induction j generalizing W u with
  | zero => have := ht.two; omega
  | succ j ih =>
    have hj := ht.two
    by_cases hg : j+1 = 2
    · have : j = 1 := by omega
      subst j
      exact ht.endgame hc hd hω
    have hl : 2 ≤ j := by omega
    let h := removals k u
    have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    obtain ⟨hk,hm,hb,_⟩ := ht.remaining hc hl (rfl : h = _)
    let w := (↑(W.card-h):ℝ)/j
    have hw : (↑(W.card-h):ℝ) = j*w := (mul_div_cancel₀ _ hj'.ne').symm
    obtain ⟨hs,he⟩ := ht.advance hc hl rfl hw
    have hp := (hs.lower hc).1
    have hu := (ht.lower hc).1
    have ha : Available G W (nextCap Q) j (W.card-h) w⁻¹ := by
      intro S _ hx
      exact ih (u := w) (hx.symm ▸ hs)
    refine fair_step (Nat.cast_pos.mp (hc.pos.trans_le hc.lo)) hk hm (fun x _ => hd x)
      (inv_pos.mpr hp).le ha ?_ ?_ ?_ ?_
    · unfold nextCap
      rw [Nat.cast_succ,inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)),
        div_mul_eq_mul_div,one_le_div (mul_pos (by positivity) hc.pos)]
      exact hb
    · rw [ht.size,Nat.cast_succ,mul_assoc,mul_inv_cancel₀ hu.ne',mul_one]
    · rw [hw,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hp hu]
    exact he

theorem draw_uniform (hR : 16 ≤ R) {Q : ℕ} (hQ : R^10 ≤ (Q:ℝ))
    (hj : 3 ≤ j) (hl : (j:ℝ) ≤ R) (hn : Fintype.card V = j*Q)
    (hd : ∀ x, (G.degree x:ℝ) + 1 ≤ (1+2/R^6)*Q)
    (hω : (G.cliqueNum:ℝ) ≤ (1-1/(8*R))*Q) :
    ∃ p : Law (Fin j → V), Fair G Finset.univ (nextCap Q) (Q:ℝ)⁻¹ p := by
  have hr : 0 < R := by linarith
  have hm : ((Finset.univ : Finset V).card:ℝ) = (j:ℝ)*(Q:ℝ) := by
    rw [Finset.card_univ,hn,Nat.cast_mul]
  obtain ⟨hc,ht⟩ := start_track hR hQ (by omega) hl hm
  refine ht.draw hc (fun x => ?_) (hω.trans_eq ?_)
  · rw [card_zone]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_one]
    exact (hd x).trans (Nat.le_ceil _)
  field_simp
  ring

end Papers.Paper01.Coloring
