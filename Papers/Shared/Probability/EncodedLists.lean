module

public import Papers.Shared.Probability.MassBound
public import Papers.Shared.Probability.FullPrescriptions

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical
variable {J X : Type*} {P V : J → Type*} {L : ∀ j, P j → Finset (V j)}
  {code : Sample L → Sigma P → X} {w : X → ℝ} {D : Finset X}
  {σ τ : Sample L}

/-- An encoding of observations at tagged positions, with the price of
each observation under independent draws from the lists. -/
structure Encoding (L : ∀ j, P j → Finset (V j)) (code : Sample L → Sigma P → X)
    (w : X → ℝ) : Prop where
  inject : ∀ σ, Function.Injective (code σ)
  recover : ∀ σ τ p q, code σ p = code τ q → tagged τ p = tagged σ p
  price : ∀ σ p, w (code σ p) = 1 / ((L p.1 p.2).card : ℝ)

def Recorded (code : Sample L → Sigma P → X) (σ : Sample L) (D : Finset X) :=
  ∀ d ∈ D, ∃ p, code σ p = d

def ticket (w : X → ℝ) (D : Finset X) := ∏ d ∈ D, w d

theorem ticket_nonneg (hw : ∀ x, 0 ≤ w x) (D : Finset X) : 0 ≤ ticket w D :=
  Finset.prod_nonneg fun x _ => hw x

theorem Encoding.capture_weight (h : Encoding L code w) (σ : Sample L) (S : Finset (Sigma P)) :
    drawWeight L (capture σ S) = ticket w (S.image (code σ)) := by
  have hh (l : List (Sigma P)) (hl : l.Nodup) :
      drawWeight L (l.map (record σ)) = ∏ p ∈ l.toFinset, w (code σ p) := by
    induction l with
    | nil => simp [drawWeight]
    | cons p l ih =>
      obtain ⟨hp,ht⟩ := List.nodup_cons.mp hl
      rw [List.map_cons,drawWeight,ih ht,List.toFinset_cons,
        Finset.prod_insert (by simpa only [List.mem_toFinset] using hp),h.price]
      rfl
  rw [capture,hh S.toList (Finset.nodup_toList S),Finset.toList_toFinset,
    ticket,Finset.prod_image (h.inject σ).injOn]

variable [Fintype J] [∀ j, Fintype (P j)]

def observed (code : Sample L → Sigma P → X) (σ : Sample L) (D : Finset X) :=
  Finset.univ.filter fun p => code σ p ∈ D

theorem mem_observed {p : Sigma P} : p ∈ observed code σ D ↔ code σ p ∈ D := by
  simp only [observed,Finset.mem_filter,Finset.mem_univ,true_and]

theorem Recorded.image (hd : Recorded code σ D) : (observed code σ D).image (code σ) = D := by
  ext d
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact mem_observed.mp hp
  intro h
  obtain ⟨p,rfl⟩ := hd d h
  exact Finset.mem_image.mpr ⟨p,mem_observed.mpr h,rfl⟩

theorem Encoding.length (h : Encoding L code w) (hd : Recorded code σ D) :
    (capture σ (observed code σ D)).length = D.card := by
  rw [capture,List.length_map,Finset.length_toList,
    ← Finset.card_image_of_injective _ (h.inject σ),hd.image]

theorem Encoding.capture_of_recorded (h : Encoding L code w) (σ : Sample L)
    (hd : Recorded code τ D) : τ ∈ event L (capture σ (observed code σ D)) := by
  rw [capture_event]
  intro p hp
  obtain ⟨q,hq⟩ := hd _ (mem_observed.mp hp)
  exact h.recover σ τ p q hq.symm

def Uses (code : Sample L → Sigma P → X) (R : Sigma P ⊕ Sigma V → Finset X) :=
  ∀ σ p, code σ p ∈ R (.inl p) ∧ code σ p ∈ R (.inr (tagged σ p))

theorem Uses.witness {R : Sigma P ⊕ Sigma V → Finset X} (h : Uses code R)
    {a : Sigma P ⊕ Sigma V} (ha : a ∈ resources (capture σ (observed code σ D))) :
    ∃ d ∈ D, d ∈ R a := by
  rw [capture_resources] at ha
  rcases Finset.mem_disjSum.mp ha with ⟨p,hp,rfl⟩|⟨v,hv,rfl⟩
  · exact ⟨_,mem_observed.mp hp,(h σ p).1⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨_,mem_observed.mp hp,(h σ p).2⟩

end Papers.Shared.Listed
