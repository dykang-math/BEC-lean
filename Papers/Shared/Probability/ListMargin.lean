module

public import Papers.Shared.Probability.IndependentLists

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

variable {J : Type*} {P V : J → Type*}
  [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]
  {L : ∀ a, P a → Finset (V a)}

/-- A uniform list margin for all prescriptions of length at most m. -/
structure Margin (L : ∀ a, P a → Finset (V a)) (m : ℕ) : Prop where
  same : ∀ a, Fintype.card (P a) = Fintype.card (V a)
  room : ∀ a p, 2*((restricted (L a)).card+m) ≤ (L a p).card

theorem Margin.strict (h : Margin L 4) (a) (x) : (restricted (L a)).card < (L a x).card := by
  have := h.room a x
  omega

theorem Margin.half {m : ℕ} (h : Margin L m) {ds : List (Assignment P V)}
    (hv : Valid L ds) (hl : ds.length ≤ m) : HalfLoss L ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    rw [List.length_cons] at hl
    have hu : (earlier ds d.a).card ≤ ds.length := by
      rw [earlier_card hv.1]
      exact List.length_filter_le _ _
    exact ⟨ih hv.1 (by omega),le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
      (show (earlier ds d.a).card ≤ m by omega) _)) (h.room d.a d.x)⟩

theorem Margin.exists (h : Margin L 4) : Nonempty (Sample L) :=
  sample_nonempty L h.same h.strict

end Papers.Shared.Listed
