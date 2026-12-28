module

public import Papers.Paper01.Both.EvenComponents
public import Papers.Paper01.Both.MoveCell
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

structure Balanced (β : ℝ) (f : Frame G ε) (g : Frame F ε)
    (O : ↥f.Z → ↥g.Z → Prop) (t : ↥f.Z → ℕ) : Prop extends Margins β f g O t where
  few : FewSmall β t
  parity : 0 < Fintype.card g.Node → (∀ i, 0 < t i → t i = 2) → EvenParts g.graph

theorem Balanced.transport (m : Balanced β f g O t) {O' : ↥f.Z → ↥g.Z → Prop}
    (he : ∀ i, (line O' i).card = (line O i).card) : Balanced β f g O' t :=
  ⟨m.toMargins.transport he,m.few,m.parity⟩

theorem Board.adjusted (h : Board k n ε β f g) (m : Margins β f g O t)
    (hi : t i = 2) (hr : t r = 2) (hn : ¬ O i j) (ho : O r j) :
    Margins β f g (move O i r j) (adjust t i r) := by
  have ne : i ≠ r := by rintro rfl; contradiction
  refine ⟨?_,(adjust_total hi hr ne).trans m.total,?_,?_⟩
  · intro a
    have ha := m.account a
    by_cases hai : a = i
    · subst a
      rw [move_open hn ho,adjust,ite_eq_left rfl]
      omega
    by_cases har : a = r
    · subst a
      rw [adjust,ite_eq_right ne.symm,ite_eq_left rfl]
      have := move_close hn ho
      omega
    rw [move_other _ _ hai har,adjust,ite_eq_right hai,ite_eq_right har]
    exact ha
  · intro a ha
    apply m.active a
    unfold adjust at ha
    split at ha
    · subst a
      omega
    split at ha
    · subst a
      omega
    exact ha
  intro a
  have hw : (64:ℝ) ≤ width G := by
    have hc : (64:ℝ) ≤ k := by exact_mod_cast h.range.count
    exact hc.trans h.real_width
  unfold adjust
  split
  · norm_num
    linarith only [hw]
  split
  · norm_num
    linarith only [hw]
  exact m.upper a

theorem adjust_few {I : Type*} [Fintype I] {t : I → ℕ} {E : Finset I}
    (he : (E.card:ℝ) + 1 ≤ β * Fintype.card I) (ha : ∀ i ∉ E, t i = 2)
    (ht : ∀ i, 0 < t i → t i = 2) (i r : I) : FewSmall β (adjust t i r) := by
  have hm : topSize (adjust t i r) ≤ 3 := by
    apply Finset.sup_le
    intro a _
    have := ht a
    unfold adjust
    split
    · decide
    split
    · decide
    omega
  have hs : Finset.univ.filter (fun a => adjust t i r a + 1 < topSize (adjust t i r))
      ⊆ insert i E := by
    intro a hh
    have hx := (Finset.mem_filter.mp hh).2
    by_contra hne
    have hn : a ≠ i := fun heq => hne (Finset.mem_insert.mpr (Or.inl heq))
    have hv := ha a (fun he' => hne (Finset.mem_insert.mpr (Or.inr he')))
    rw [adjust,ite_eq_right hn] at hx
    split at hx <;> omega
  exact le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans
    (Finset.card_insert_le _ _))) (by simpa using he)

theorem Board.correction (h : Board k n ε β f g) (m : Margins β f g O t)
    {E : Finset ↥f.Z} (he : (E.card:ℝ) + 1 ≤ β * Fintype.card ↥f.Z)
    (ha : ∀ i ∉ E, t i = 2) (ht : ∀ i, 0 < t i → t i = 2)
    (hi : i ∉ E) (hr : r ∉ E) (hn : ¬ O i j) (ho : O r j) :
    Balanced β f g (move O i r j) (adjust t i r) := by
  refine ⟨h.adjusted m (ha i hi) (ha r hr) hn ho,adjust_few he ha ht i r,?_⟩
  intro _ hp
  have hu : adjust t i r i = 1 := ite_eq_left rfl
  have := hp i (by rw [hu]; decide)
  omega

end Papers.Paper01.Both
