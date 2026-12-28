module

public import Papers.Paper01.Coloring.CliqueGap
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {s L β γ K U N a m : ℝ}

structure Room (s γ L β : ℝ) : Prop extends Ready s L β where
  slack : 512 ≤ γ*L
  small : γ ≤ 1
  slow2 : L ≤ Real.sqrt s

theorem Ready.room_of_boost {q : ℝ} (hs : Ready s L β) (hb : Boost s γ β q L) :
    Room s γ L β := by
  exact ⟨hs,by linarith only [hb.room,mul_le_mul_of_nonneg_right hb.le hs.pos.le],
    hb.small,hb.slow⟩

theorem Room.gamma (h : Room s γ L β) : 0 < γ :=
  pos_of_mul_pos_left (by linarith only [h.slack] : 0 < γ*L) h.pos.le

theorem Room.slack_at (h : Room s γ L β) (hk : L ≤ K) : 512 ≤ γ*K :=
  h.slack.trans (mul_le_mul_of_nonneg_left hk h.gamma.le)

theorem Room.shortage (h : Room s γ L β) (hk : 0 < K) :
    512*(K/L) ≤ γ*K := by
  rw [← mul_div_assoc,div_le_iff₀ h.pos,mul_right_comm γ]
  exact mul_le_mul_of_nonneg_right h.slack hk.le

/-- Combine the three kinds of excluded vertices with the lower bound
for the total volume of the palette. -/
theorem Room.candidates (h : Room s γ L β) (hk : 0 < K)
    (hn : 2 ≤ N) (hu : N ≤ 3*L) (ht : (1-β)*K*(N-1) ≤ U)
    (hv : U ≤ L*K) (hm : m ≤ N)
    (he : U ≤ a + (2*(K/L^7)*N + β*U + 2*s^2*((s^8)⁻¹*K))) :
    0 < a ∧ (m-2)*((1+β)*K)+(1-γ/4)*K ≤ a := by
  have hp := h.pos
  have hs : 0 < s := by linarith [h.large]
  have hb := h.betaPos
  have hl : β*L*K ≤ K/L := by
    rw [le_div_iff₀ hp,mul_right_comm,mul_assoc β,← sq]
    exact mul_le_of_le_one_left hk.le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 8)) hb.le).trans
        (h.tiny.trans (by norm_num)))
  have h₁ : 2*(K/L^7)*N ≤ 6*(K/L) := by
    apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(K/L^7) by positivity)).trans
    have hr : K/L^7 * L ≤ K/L := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp,mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) hk.le
    linarith only [hr]
  have h₂ : β*U ≤ K/L := (mul_le_mul_of_nonneg_left hv hb.le).trans
    (by rwa [← mul_assoc])
  have h₃ : 2*s^2*((s^8)⁻¹*K) ≤ 2*(K/L) := by
    have hr : s^2*(s^8)⁻¹ ≤ L⁻¹ := by
      rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) hp,one_mul]
      apply (mul_le_mul_of_nonneg_left (show L ≤ s by linarith [h.slow]) (sq_nonneg s)).trans
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by linarith [h.large]) (by decide)
    rw [div_eq_inv_mul]
    linarith only [mul_le_mul_of_nonneg_right hr hk.le]
  have h₄ : β*K*N ≤ 3*(K/L) := by
    linarith only [hl,mul_le_mul_of_nonneg_left hu (show 0 ≤ β*K by positivity)]
  have h₅ : (N-1)*K-12*(K/L) ≤ a := by
    linarith only [ht,he,h₁,h₂,h₃,h₄,mul_nonneg hb.le hk.le]
  have hg := h.shortage hk
  refine ⟨by linarith only [h₅,hg,mul_le_mul_of_nonneg_right hn hk.le,
    mul_le_of_le_one_left hk.le h.small,hk],?_⟩
  apply (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hm 2)
    (by positivity : 0 ≤ (1+β)*K)) le_rfl).trans
  linarith only [h₅,hg,h₄,mul_nonneg hb.le hk.le,div_pos hk hp]

end Papers.Paper01.Coloring
