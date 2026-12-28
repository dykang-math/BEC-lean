module

public import Papers.Paper01.Both.SmallTotals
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

/-- The two frames before rounding. No order of the two unit counts is fixed. -/
structure Board (k n : ℕ) (ε β : ℝ) (f : Frame G ε) (g : Frame F ε) : Prop where
  range : Window k ε β
  first : Selected f β
  second : Selected g β
  card : Fintype.card V = n
  card' : Fintype.card W = n
  wide : k ≤ D G
  wide' : k ≤ D F
  lower : D G * D F ≤ n + 1
  upper : (n:ℝ) ≤ (1+2*delta (k-1))*width G*width F

theorem Board.swap (h : Board k n ε β f g) : Board k n ε β g f := by
  refine ⟨h.range,h.second,h.first,h.card',h.card,h.wide',h.wide,?_,?_⟩
  · rw [Nat.mul_comm]; exact h.lower
  rw [mul_right_comm]
  exact h.upper

theorem choose_board (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (hw : Window (s G F) (structuralEpsilon (s G F)) (psi (s G F)))
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n)
    (h₁ : D G * D F ≤ n+1)
    (h₂ : (n:ℝ) ≤ (1 + 2 * delta (d G F)) * ↑(D G * D F))
    (hg : averageDeficit G < 3*psi (s G F)^8) (hf : averageDeficit F < 3*psi (s G F)^8) :
    ∃ f g, Board (G := G) (F := F) (s G F) n (structuralEpsilon (s G F)) (psi (s G F)) f g := by
  have hu : s G F ≤ D G := min_le_left ..
  have hv : s G F ≤ D F := min_le_right ..
  obtain ⟨f,ha⟩ := hw.select G hu hg.le
  obtain ⟨g,hb⟩ := hw.select F hv hf.le
  refine ⟨f,g,hw,ha,hb,hn,hn',hu,hv,h₁,?_⟩
  rw [s_eq_d_add_one,Nat.add_sub_cancel,width,width,mul_assoc,← Nat.cast_mul]
  exact h₂

theorem Board.order_pos (h : Board k n ε β f g) : 0 < n := by
  have hh := (Nat.mul_le_mul (h.range.count.trans h.wide)
    (h.range.count.trans h.wide')).trans h.lower
  omega

theorem Board.balance (h : Board k n ε β f g) :
    Fintype.card ↥f.Z * D G = n - Fintype.card f.Node + ∑ i, f.shortfall i := by
  rw [← h.card]
  exact h.first.total_shortfall h.range.scale h.first.fits

theorem Board.balance_real (h : Board k n ε β f g) :
    (Fintype.card ↥f.Z : ℝ) * width G =
      n - (Fintype.card f.Node:ℝ) + ∑ i, (f.shortfall i:ℝ) := by
  have hh := congrArg (Nat.cast : ℕ → ℝ) h.balance
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    ((h.first.nodes_le h.range.scale).trans_eq h.card),Nat.cast_sum] at hh
  exact hh

theorem Board.units (h : Board k n ε β f g) :
    (Fintype.card f.Node:ℝ) ≤ errorRate β*n :=
  h.first.nodes.trans_eq (by rw [h.card])

theorem Board.gaps (h : Board k n ε β f g) :
    ∑ i, (f.shortfall i:ℝ) ≤ errorRate β*n :=
  h.first.gaps.trans_eq (by rw [h.card])

theorem Window.rate_le (h : Window k ε β) : errorRate β ≤ 1/10000 :=
  h.rate_small.trans (div_le_div_of_nonneg_right h.beta_one (by norm_num))

theorem Board.remaining (h : Board k n ε β f g) :
    Fintype.card f.Node + Fintype.card g.Node < n := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr h.order_pos
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_add]
  linarith only [h.units,h.swap.units,mul_le_mul_of_nonneg_right h.range.rate_le hn.le,hn]

end Papers.Paper01.Both
