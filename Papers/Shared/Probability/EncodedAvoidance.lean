module

public import Papers.Shared.Probability.EncodedLists

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical
variable {J X : Type*} {P V : J → Type*} {L : ∀ j, P j → Finset (V j)}
  {code : Sample L → Sigma P → X} {w : X → ℝ} {D : Finset X}
  {σ τ : Sample L}

variable [Fintype J] [∀ j, Fintype (P j)] [∀ j, Fintype (V j)]

theorem Encoding.probability (h : Encoding L code w) (hm : Margin L 4)
    (hd : Recorded code σ D) :
    (law (Draw L)).real (drawEvent L (capture σ (observed code σ D))) = ticket w D := by
  rw [draw_probability (capture_valid σ _) (fun a x =>
    Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hm.strict a x))),
    h.capture_weight,hd.image]

/-- A family of forbidden sets of observations need not come with an order
or an extension to a full sample. Only realizable sets enter the local lemma. -/
theorem Encoding.avoid [Fintype X] (h : Encoding L code w) (hm : Margin L 4)
    (R : Sigma P ⊕ Sigma V → Finset X) (hr : Uses code R) (B : Finset X → Prop)
    (hb : ∀ D, B D → D.Nonempty ∧ D.card ≤ 4) {η : ℝ}
    (hη : 0 ≤ η) (hsmall : 8 * 16 * η ≤ 1/4)
    (hc : ∀ a, MassBound (ticket w) (fun D => B D ∧ ∃ d ∈ D, d ∈ R a) η) :
    ∃ σ : Sample L, ∀ D, B D → ¬Recorded code σ D := by
  let ι := {D : Finset X // B D ∧ ∃ σ, Recorded code σ D}
  let witness : ι → Sample L := fun d => d.property.2.choose
  have hd (d : ι) : Recorded code (witness d) d.val := d.property.2.choose_spec
  let F : ι → List (Assignment P V) := fun d => capture (witness d) (observed code (witness d) d.val)
  have hv (d : ι) : Valid L (F d) := capture_valid ..
  have hl (d : ι) : (F d).length ≤ 4 := (h.length (hd d)).le.trans (hb d.val d.property.1).2
  have hn (d : ι) : F d ≠ [] := by
    have hpos : 0 < (F d).length := (Finset.card_pos.mpr
      (hb d.val d.property.1).1).trans_eq (h.length (hd d)).symm
    exact List.ne_nil_of_length_pos hpos
  have hw (a) : resourceWeight (resources ∘ F)
      (fun d => (law (Draw L)).real (drawEvent L (F d))) a ≤ η := by
    unfold resourceWeight
    refine (hc a).pull (Q := fun d => a ∈ resources (F d)) (fun d : ι => d.val)
      Subtype.val_injective (fun d ha => ⟨d.property.1,hr.witness ha⟩)
      (g := fun d => (law (Draw L)).real (drawEvent L (F d)))
      (fun d _ => h.probability hm (hd d)) _ ?_
    intro d hda
    simp only [Finset.mem_filter] at hda
    exact hda.2
  obtain ⟨σ,hs⟩ := exists_avoiding_four hm.same hm.strict hv
    (fun d => hm.half (hv d) (hl d)) hn hl hη hsmall hw
  refine ⟨σ,fun D hD hs' => ?_⟩
  let d : ι := ⟨D,hD,σ,hs'⟩
  exact hs d (h.capture_of_recorded (witness d) (D := d.val) hs')

/-- Convert budgets at individual observations into resource budgets. -/
theorem Encoding.avoid_by_cost [Fintype X] (h : Encoding L code w) (hm : Margin L 4)
    (R : Sigma P ⊕ Sigma V → Finset X) (hr : Uses code R) (B : Finset X → Prop)
    (hb : ∀ D, B D → D.Nonempty ∧ D.card ≤ 4) {η : ℝ}
    (hη : 0 ≤ η) (hsmall : 8 * 16 * η ≤ 1/4)
    (hw : ∀ x, 0 ≤ w x) (cost : X → ℝ)
    (hc : ∀ d, MassBound (ticket w) (fun D => B D ∧ d ∈ D) (cost d))
    (hs : ∀ a, ∑ d ∈ R a, cost d ≤ η) :
    ∃ σ : Sample L, ∀ D, B D → ¬Recorded code σ D := by
  apply h.avoid hm R hr B hb hη hsmall
  intro a
  refine MassBound.mono ?_ (hs a)
  apply MassBound.cover (R := fun d D => B D ∧ d ∈ D) (ticket_nonneg hw) _ (fun d _ => hc d)
  rintro D ⟨hD,d,hd,ha⟩
  exact ⟨d,ha,hD,hd⟩

end Papers.Shared.Listed
