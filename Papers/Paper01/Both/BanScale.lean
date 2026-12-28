module

public import Papers.Paper01.Both.Barred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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


open Papers.Shared.Relabel Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}


variable {b₀ : ↥g.Z → Finset f.Node} {d₀ : ↥f.Z → Finset g.Node}
  {S : V → Finset (Finset V)} {T : W → Finset (Finset W)}

theorem Board.nodes_area (h : Board k n ε β f g) :
    (Fintype.card f.Node:ℝ) ≤ 4*errorRate β * Fintype.card ↥f.Z * Fintype.card ↥g.Z := by
  linarith only [h.units,mul_le_mul_of_nonneg_left h.area h.range.rate_pos.le]

theorem Balanced.top_bound (m : Balanced β g f (Function.swap O) u) (h : Board k n ε β f g) :
    (topSize u:ℝ) ≤ 9 * errorRate β * Fintype.card ↥f.Z := by
  apply le_of_mul_le_mul_right _ h.swap.count_pos
  linarith only [m.size h.swap,h.nodes_area,h.swap.count_pos,
    mul_le_mul_of_nonneg_right h.enough h.swap.count_pos.le]

theorem Window.budget (h : Window k ε β) :
    4*Parts.rate ε^2 * (9 * errorRate β) ≤ β^4 := by
  have hp : 0 ≤ 4 * β * Parts.rate ε :=
    mul_nonneg (by have := h.beta; positivity) (zero_le_one.trans h.scale.rate_ge)
  have ht := pow_le_pow_left₀ hp h.slow 2
  have hx := mul_le_mul_of_nonneg_right ht (pow_pos h.beta 5).le
  unfold errorRate
  linarith only [hx,pow_le_pow_of_le_one h.beta.le h.beta_one (by decide : 4 ≤ 5),
    pow_pos h.beta 4]

theorem Board.ban_budget (h : Board k n ε β f g) (p : Split u b₀)
    (m : Balanced β g f (Function.swap O) u) (t : ↥f.Z → ℕ) (x : g.Node) :
    ((row (barred f g b₀ t) x).card:ℝ) ≤ β^4 * Fintype.card ↥f.Z := by
  apply (h.vertex_cost p t x).trans
  apply (mul_le_mul_of_nonneg_left (m.top_bound h) (by positivity :
    0 ≤ 4*Parts.rate ε^2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.range.budget h.count_pos.le

theorem Balanced.marked_bound (m : Balanced β f g O t)
    (ho : Fintype.card f.Node ≤ Fintype.card g.Node) (hi : 0 < t i) :
    β^3 * Fintype.card ↥f.Z * (f.heavyAt i.val).card ≤ (Fintype.card g.Node:ℝ) := by
  have ht := m.active i hi
  rwa [Active,peak,max_eq_right (Nat.cast_le.mpr ho)] at ht

theorem Balanced.no_small_ban (m : Balanced β f g O t) (h : Board k n ε β f g)
    (ho : Fintype.card f.Node ≤ Fintype.card g.Node)
    (hs : (Fintype.card g.Node:ℝ) < β^3 * Fintype.card ↥f.Z)
    (b₀ : ↥g.Z → Finset f.Node) (x : g.Node) : row (barred f g b₀ t) x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨ht,j,hj,_⟩ := mem_row.mp hi
  obtain ⟨y,_,hy⟩ := (Finset.mem_filter.mp hj).2
  have hh : (1:ℝ) ≤ (f.heavyAt i.val).card := by
    have h₁ : 1 ≤ (f.heavyAt i.val).card := Finset.card_pos.mpr ⟨y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
    exact_mod_cast h₁
  exact hs.not_ge ((le_mul_of_one_le_right
    (mul_nonneg (pow_pos h.range.beta 3).le h.count_pos.le) hh).trans (m.marked_bound ho ht))

end Papers.Paper01.Both
