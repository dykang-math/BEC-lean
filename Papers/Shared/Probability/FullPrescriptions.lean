module

public import Papers.Shared.Probability.BijectionLocalLemma

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

variable {J : Type*} {P V : J → Type*} {L : ∀ j, P j → Finset (V j)}

/-- A prescription recorded from a real sample on a finite set of tagged positions. -/
def record (σ : Sample L) (p : Sigma P) : Assignment P V :=
  ⟨p.1, p.2, (σ p.1).val p.2⟩

def tagged (σ : Sample L) : Sigma P ≃ Sigma V :=
  Equiv.sigmaCongrRight fun j => (σ j).val

theorem record_positions (σ : Sample L) (l : List (Sigma P)) :
    positions (l.map (record σ)) = l.toFinset := by
  ext p
  simp [positions, record, Assignment.pos, Function.comp_def]

theorem record_values (σ : Sample L) (l : List (Sigma P)) :
    values (l.map (record σ)) = l.toFinset.image (tagged σ) := by
  ext v
  simp only [values, List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨record σ p, ⟨p,hp,rfl⟩,rfl⟩

theorem record_valid (σ : Sample L) {l : List (Sigma P)} (h : l.Nodup) :
    Valid L (l.map (record σ)) := by
  induction l with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp h
    refine ⟨ih h₂,?_,?_,(σ p.1).property p.2⟩
    · rw [record_positions, List.mem_toFinset]
      exact h₁
    · rw [record_values]
      intro hv
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hv
      have : u = p := (tagged σ).injective he
      exact h₁ (this ▸ List.mem_toFinset.mp hu)

def capture (σ : Sample L) (S : Finset (Sigma P)) :=
  S.toList.map (record σ)

theorem capture_valid (σ : Sample L) (S : Finset (Sigma P)) :
    Valid L (capture σ S) :=
  record_valid σ (Finset.nodup_toList _)

theorem capture_event (σ τ : Sample L) (S : Finset (Sigma P)) :
    τ ∈ event L (capture σ S) ↔ ∀ p ∈ S, tagged τ p = tagged σ p := by
  constructor
  · intro h p hp
    have he := h (record σ p) (List.mem_map_of_mem (Finset.mem_toList.mpr hp))
    exact congrArg (Sigma.mk p.1) he
  · intro h d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact Sigma.mk.inj_iff.mp (h p (Finset.mem_toList.mp hp)) |>.2 |> eq_of_heq

theorem capture_resources (σ : Sample L) (S : Finset (Sigma P)) :
    resources (capture σ S) = S.disjSum (S.image (tagged σ)) := by
  rw [resources, capture, record_positions, record_values, Finset.toList_toFinset]

theorem capture_card (σ : Sample L) (S : Finset (Sigma P)) :
    (resources (capture σ S)).card = 2 * S.card := by
  rw [capture_resources, Finset.card_disjSum,
    Finset.card_image_of_injective _ (tagged σ).injective, two_mul]

theorem capture_resource_position (σ τ : Sample L) (S : Finset (Sigma P))
    {a : Sigma P ⊕ Sigma V} (ha : a ∈ resources (capture σ S))
    (h : τ ∈ event L (capture σ S)) :
    Sum.elim id (tagged τ).symm a ∈ S := by
  rw [capture_resources] at ha
  rcases Finset.mem_disjSum.mp ha with ⟨p,hp,rfl⟩|⟨v,hv,rfl⟩
  · exact hp
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  change (tagged τ).symm (tagged σ p) ∈ S
  rw [← (capture_event σ τ S).mp h p hp, Equiv.symm_apply_apply]
  exact hp

end Papers.Shared.Listed
