module

public import Papers.Paper01.Both.RoundedBoard
public import Papers.Shared.GraphTheory.HalfConnected
public import Papers.Paper01.Coloring.PaletteProblem
public import Papers.Paper01.Parts.UnitBounds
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


open Papers.Shared.Rounding Tables Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}

theorem Margins.even (m : Margins β f g O t) (h : ∀ i, 0 < t i → t i = 2) :
    Even (Fintype.card g.Node) := by
  rw [← m.total]
  refine Finset.even_sum _ (fun i _ => ?_)
  by_cases hi : 0 < t i
  · rw [h i hi]
    exact ⟨1,rfl⟩
  rw [Nat.eq_zero_of_not_pos hi]
  exact ⟨0,rfl⟩

theorem Board.closed_degree (h : Board k n ε β f g) (x : g.Node) :
    g.graph.degree x + 1 ≤ D F := by
  have ht := (h.second.unit_bounds h.range.scale).degree x
  rw [Frame.closed,width] at ht
  exact_mod_cast ht

theorem Board.connected_even (h : Board k n ε β f g) (hx : 2 * D F ≤ Fintype.card g.Node)
    (he : Even (Fintype.card g.Node)) : EvenParts g.graph := by
  have hc : g.graphᶜ.Preconnected := by
    apply Papers.Shared.preconnected_half
    intro x
    rw [SimpleGraph.degree_compl]
    have := h.closed_degree x
    omega
  intro c
  rwa [Papers.Shared.component_order hc c]

theorem Board.omitted (h : Board k n ε β f g) (m : Margins β f g O t)
    (hn : Fintype.card g.Node < 2 * D F) (he : Even (Fintype.card g.Node))
    {i} (hi : t i = 2) : ∃ j, ¬ O i j := by
  have hb := h.swap.balance
  have hh := h.lower
  obtain ⟨d,hd⟩ := he
  have hl : D G < Fintype.card ↥g.Z + 2 := by
    by_contra! hu
    have hm := Nat.mul_le_mul_right (D F) hu
    rw [Nat.add_mul] at hm
    omega
  have he : (line O i).card < Fintype.card ↥g.Z := by
    have := m.account i
    omega
  by_contra! hu
  have heq : line O i = Finset.univ :=
    Finset.eq_univ_of_forall fun j => mem_line.mpr (hu j)
  rw [heq,Finset.card_univ] at he
  exact (lt_irrefl _ he)

end Papers.Paper01.Both
