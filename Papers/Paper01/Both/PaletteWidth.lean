module

public import Papers.Paper01.Both.BalancedBoard
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Rounding Tables Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}

/-- The number of colors for the units of the second graph is
the number of parts of the first graph. -/
theorem Board.width_colors (h : Board k n ε β f g) :
    width F ≤ (1+β)*Fintype.card ↥f.Z := by
  linarith only [h.dimensions.1,h.count_pos,h.range.beta,
    mul_le_mul_of_nonneg_right h.range.rate_small (width_pos F).le,
    mul_le_mul_of_nonneg_left h.half h.range.beta.le,
    mul_pos h.range.beta (width_pos F)]

theorem Board.color_degree (h : Board k n ε β f g) (x : g.Node) :
    (g.graph.degree x:ℝ) + 1 ≤ (1+β)*Fintype.card ↥f.Z :=
  ((h.second.unit_bounds h.range.scale).degree x).trans h.width_colors

theorem Board.width_square (h : Board k n ε β f g) :
    (1 - ε^100/4)*width F^2 ≤ (Fintype.card ↥f.Z:ℝ)^2 := by
  have hu : 8 * errorRate β ≤ ε^100/4 := by
    linarith only [h.range.rate_small,h.range.fast,h.range.beta]
  linarith only [sq_nonneg ((Fintype.card ↥f.Z:ℝ) - width F),
    mul_le_mul_of_nonneg_right h.dimensions.1 (width_pos F).le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg (width F))]

theorem Board.color_edges (h : Board k n ε β f g) (x : g.Node) :
    (Paper01.t g.graph x:ℝ) ≤ (1-ε^100/4)*(Fintype.card ↥f.Z:ℝ)^2 := by
  have hn : 0 ≤ 1 - ε^100/4 := by
    linarith only [pow_le_one₀ h.range.pos.le h.range.one (n := 100)]
  apply ((h.second.unit_bounds h.range.scale).edges x).trans
  linarith only [mul_le_mul_of_nonneg_left h.width_square hn,
    sq_nonneg (ε^100*width F)]

theorem Balanced.size (m : Balanced β f g O t) (h : Board k n ε β f g) :
    (topSize t:ℝ) * Fintype.card ↥f.Z ≤
    Fintype.card ↥f.Z + 2 * (Fintype.card g.Node:ℝ) := by
  by_cases hx : 1 ≤ topSize t
  · have hb : β ≤ 1/2 := h.range.tiny.trans (by norm_num)
    have hh := m.few.lower hx
    rw [m.total] at hh
    have ht : (1:ℝ) ≤ topSize t := by exact_mod_cast hx
    have ha := mul_le_mul_of_nonneg_right hb
      (mul_nonneg h.count_pos.le (sub_nonneg.mpr ht))
    linarith only [ha,hh]
  rw [show topSize t = 0 by omega,Nat.cast_zero,zero_mul]
  positivity

theorem Balanced.top (m : Balanced β f g O t) (h : Board k n ε β f g) :
    (topSize t:ℝ) ≤ 2*width G := by
  have hx : Nonempty ↥f.Z := Fintype.card_pos_iff.mp (Nat.cast_pos.mp h.count_pos)
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty t
  rw [topSize, he]
  have hc : (64:ℝ) ≤ k := by exact_mod_cast h.range.count
  linarith only [h.real_width,hc,m.upper i]

end Papers.Paper01.Both
