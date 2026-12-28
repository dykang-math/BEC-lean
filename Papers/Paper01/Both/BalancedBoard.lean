module

public import Papers.Paper01.Both.RepairSizes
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

theorem Near.twos (m : Near β f g O t) (hn : 0 < Fintype.card g.Node)
    (ht : ∀ i, 0 < t i → t i = 2) :
    ∃ E : Finset ↥f.Z, (E.card:ℝ)+1 ≤ β * Fintype.card ↥f.Z ∧ ∀ i ∉ E, t i = 2 := by
  obtain ⟨E,he,ha⟩ := m.regular
  have hh : ∃ i, 0 < t i := by
    by_contra! hz
    have hu := Finset.sum_eq_zero (s := Finset.univ)
      (fun i _ => Nat.eq_zero_of_le_zero (hz i))
    rw [m.total] at hu
    omega
  obtain ⟨x,hx⟩ := hh
  refine ⟨E,he,fun i hi => ht i ?_⟩
  have := ha i hi x
  rw [ht x hx] at this
  omega

theorem Board.small_E (h : Board k n ε β f g) {E : Finset ↥f.Z}
    (he : (E.card:ℝ)+1 ≤ β * Fintype.card ↥f.Z) :
    2 * E.card < Fintype.card ↥f.Z := by
  have hh : 2 * (E.card:ℝ) < Fintype.card ↥f.Z := by
    linarith only [he,h.count_pos,mul_le_mul_of_nonneg_right h.range.tiny h.count_pos.le]
  exact_mod_cast hh

/-- Repair the first side, leaving all opposite line sums invariant. -/
theorem Board.repair (h : Board k n ε β f g) (m : Near β f g O t)
    (p : Margins β g f (Function.swap O) u) :
    ∃ O' t', Balanced β f g O' t' ∧
      ∀ j, (line (Function.swap O') j).card = (line (Function.swap O) j).card := by
  by_cases ok : 0 < Fintype.card g.Node → (∀ i, 0 < t i → t i = 2) → EvenParts g.graph
  · exact ⟨O,t,⟨m.toMargins,m.few,ok⟩,fun _ => rfl⟩
  simp only [not_forall,exists_prop] at ok
  obtain ⟨hn,ht,hnc⟩ := ok
  have hc := m.even ht
  have hs : Fintype.card g.Node < 2 * D F :=
    lt_of_not_ge (fun hh => hnc (h.connected_even hh hc))
  obtain ⟨E,he,ha⟩ := m.twos hn ht
  have hlt := h.small_E he
  obtain ⟨i,hi⟩ : ∃ i, i ∉ E := by
    by_contra! hu
    have hx := congrArg Finset.card (Finset.eq_univ_of_forall hu)
    rw [Finset.card_univ] at hx
    omega
  obtain ⟨j,hj⟩ := h.omitted m.toMargins hs hc (ha i hi)
  have hnsub : ¬ line (Function.swap O) j ⊆ E := by
    intro hx
    have := Finset.card_le_card hx
    have hd := p.dense h.swap j
    omega
  obtain ⟨r,hr,hr'⟩ := Finset.not_subset.mp hnsub
  exact ⟨move O i r j,adjust t i r,
    h.correction m.toMargins he ha ht hi hr' hj ((mem_line (O := Function.swap O)).mp hr),move_column O i r j⟩

theorem Board.balanced_of_near (h : Board k n ε β f g) (m : Near β f g O t)
    (p : Near β g f (Function.swap O) u) :
    ∃ O' t' u', Balanced β f g O' t' ∧ Balanced β g f (Function.swap O') u' := by
  obtain ⟨P,a,ha,hp⟩ := h.repair m p.toMargins
  obtain ⟨Q,b,hb,hq⟩ := h.swap.repair (p.transport hp) ha.toMargins
  exact ⟨Function.swap Q,a,b,ha.transport hq,hb⟩

theorem Board.balanced {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
    {f : Frame G ε} {g : Frame F ε} (h : Board k n ε β f g) :
    ∃ O t u, Balanced β f g O t ∧ Balanced β g f (Function.swap O) u := by
  obtain ⟨O,t,u,hm,hp⟩ := h.rounded
  exact h.balanced_of_near hm hp

end Papers.Paper01.Both
