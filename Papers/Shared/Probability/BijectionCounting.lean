module

public import Papers.Shared.Probability.BijectionSwitching
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

variable {J : Type*} {P V : J → Type*} {L : ∀ a, P a → Finset (V a)}
variable {d : Assignment P V} {xs : List (Assignment P V)} {σ τ : Sample L}

variable [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]
variable {A : Set (Sample L)}

def Full (L : ∀ a, P a → Finset (V a)) : Prop := ∀ a x, L a x = Finset.univ

theorem restricted_eq_empty (h : Full L) (a : J) : restricted (L a) = ∅ := by
  ext x
  simp [mem_restricted, h a x]

theorem candidate_card_full (h : Full L) (σ : Sample L) (xs : List (Assignment P V))
    (d : Assignment P V) : (candidates σ xs d).card = denom L xs d := by
  unfold candidates denom blocked
  rw [h d.a d.x, restricted_eq_empty h, Finset.empty_union, Finset.card_empty, Nat.sub_zero,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (σ d.a).val.injective]

/-- In the unrestricted case a prescribed output can be restored in any earlier outcome. -/
theorem reverse_switch (h : Full L) (hv : Valid L (d :: xs)) (ht : τ ∈ event L xs) :
    ∃ σ ∈ event L (d :: xs), ∃ w ∈ candidates σ xs d, Swapped σ τ d w := by
  let w := (τ d.a).val d.x
  obtain ⟨σ, hs⟩ := exists_swapped τ d w (fun x => by rw [h]; exact Finset.mem_univ _)
  have hd : Holds σ d := (hs.1 d.x).trans (Equiv.swap_apply_right _ _)
  have hprev : σ ∈ event L xs := by
    intro c hc
    exact hs.symm.pullBack hd (fun he => hv.2.1 (he ▸ mem_positions hc))
      (fun he => hv.2.2.1 (he ▸ mem_values hc)) (ht c hc)
  refine ⟨σ, mem_event_cons.mpr ⟨hprev, hd⟩, w, ?_, hs.symm⟩
  refine Finset.mem_sdiff.mpr ⟨(τ d.a).property d.x, ?_⟩
  rintro hm
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
  rw [blocked, restricted_eq_empty h, Finset.empty_union] at hx
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_earlier.mp hx))
  obtain ⟨b, z, y⟩ := c
  change (⟨b, z⟩ : Sigma P) = ⟨d.a, x⟩ at eq
  cases eq
  have same : (τ d.a).val x = (σ d.a).val x := (ht _ hc).trans (Eq.symm (hprev _ hc))
  have xx : x = d.x := (τ d.a).val.injective (same.trans he)
  rw [xx] at hx
  exact hv.2.1 (mem_earlier.mp hx)

abbrev Stage (A : Set (Sample L)) (xs : List (Assignment P V)) := ↥(event L xs ∩ A)

abbrev Choices (A : Set (Sample L)) (xs : List (Assignment P V)) (d : Assignment P V) :=
  Σ σ : Stage A (d :: xs), ↥(candidates σ.val xs d)

theorem switch_exists (hv : Valid L (d :: xs)) (ha : Stable A d)
    (z : Choices A xs d) : ∃ τ : Stage A xs, Swapped z.1.val τ.val d z.2.val := by
  obtain ⟨hp, hd⟩ := mem_event_cons.mp z.1.property.1
  obtain ⟨τ, hs⟩ := exists_swapped _ _ _ (candidate_safe hd z.2.property)
  exact ⟨⟨τ, hs.preserve hd z.2.property hv.2.1 hp, ha hs hd z.1.property.2⟩, hs⟩

/-- The output at the prescribed position recovers w. Applying the same swap recovers σ. -/
theorem switch_injective (hv : Valid L (d :: xs)) (ha : Stable A d) :
    Function.Injective (fun z => Classical.choose (switch_exists hv ha z)) := by
    rintro ⟨σ, w⟩ ⟨τ, u⟩ he
    have h := Classical.choose_spec (switch_exists hv ha ⟨σ, w⟩)
    have k := Classical.choose_spec (switch_exists hv ha ⟨τ, u⟩)
    change Classical.choose (switch_exists hv ha ⟨σ, w⟩) =
      Classical.choose (switch_exists hv ha ⟨τ, u⟩) at he
    rw [he] at h
    have hw : w.val = u.val :=
      (h.output (mem_event_cons.mp σ.property.1).2).symm.trans
        (k.output (mem_event_cons.mp τ.property.1).2)
    change Swapped σ.val _ d w.val at h
    rw [hw] at h
    have e : σ = τ := Subtype.ext (h.symm.unique k.symm)
    subst τ
    exact congrArg (Sigma.mk σ) (Subtype.ext hw)

def switchEmbedding (hv : Valid L (d :: xs)) (ha : Stable A d) :
    Choices A xs d ↪ Stage A xs :=
  ⟨_, switch_injective hv ha⟩

omit [∀ a, Fintype (P a)] [∀ a, Fintype (V a)] in
theorem stable_univ (L : ∀ a, P a → Finset (V a)) (d : Assignment P V) :
    Stable (Set.univ : Set (Sample L)) d := fun _ _ _ _ _ _ => Set.mem_univ _

theorem switch_surjective (h : Full L) (hv : Valid L (d :: xs)) :
    Function.Surjective (switchEmbedding hv (stable_univ L d)) := by
  intro τ
  obtain ⟨σ, hs, w, hw, he⟩ := reverse_switch h hv τ.property.1
  let z : Choices Set.univ xs d := ⟨⟨σ, hs, Set.mem_univ _⟩, w, hw⟩
  exact ⟨z, Subtype.ext ((Classical.choose_spec
    (switch_exists hv (stable_univ L d) z)).unique he)⟩

omit [∀ a, Fintype (P a)] [∀ a, Fintype (V a)] in
theorem event_nil (L : ∀ a, P a → Finset (V a)) :
    event L [] = Set.univ := by
  ext σ
  simp [event]

variable [Fintype J]

theorem step_card_le (hv : Valid L (d :: xs)) (ha : Stable A d) :
    denom L xs d * Fintype.card (Stage A (d :: xs)) ≤ Fintype.card (Stage A xs) := by
  refine le_trans ?_ (Fintype.card_le_of_embedding (switchEmbedding hv ha))
  unfold Choices
  rw [Fintype.card_sigma, mul_comm]
  simpa only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun z _ => candidate_card
      (z : Stage A (d :: xs)).val xs d))

theorem step_card_eq (h : Full L) (hv : Valid L (d :: xs)) :
    denom L xs d * Fintype.card (Stage Set.univ (d :: xs) (L := L)) =
      Fintype.card (Stage Set.univ xs (L := L)) := by
  let e := Equiv.ofBijective (switchEmbedding hv (stable_univ L d))
    ⟨Function.Embedding.injective _, switch_surjective h hv⟩
  rw [← Fintype.card_congr e]
  unfold Choices
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, candidate_card_full h, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

theorem stage_nil (A : Set (Sample L)) : Fintype.card (Stage A []) = Fintype.card A := by
  simp only [Stage, event_nil, Set.univ_inter]

theorem stage_card_le (hv : Valid L xs) (hp : Positive L xs) (hs : ∀ d ∈ xs, Stable A d) :
    (Fintype.card (Stage A xs) : ℝ) ≤ weight L xs * Fintype.card A := by
  induction xs with
  | nil =>
    rw [weight, one_mul]
    exact_mod_cast (stage_nil A).le
  | cons d xs ih =>
    have hd : (0 : ℝ) < denom L xs d := by exact_mod_cast hp.2
    have hc : (denom L xs d : ℝ) * Fintype.card (Stage A (d :: xs)) ≤
        Fintype.card (Stage A xs) := by
      exact_mod_cast step_card_le hv (hs d (by simp))
    rw [weight, mul_assoc, one_div, le_inv_mul_iff₀ hd]
    exact hc.trans (ih hv.1 hp.1 (fun c hc => hs c (List.mem_cons_of_mem _ hc)))

theorem stage_card_full (h : Full L) (hv : Valid L xs) (hp : Positive L xs) :
    (Fintype.card (Stage (L := L) Set.univ xs) : ℝ) =
      weight L xs * Fintype.card (Set.univ : Set (Sample L)) := by
  induction xs with
  | nil =>
    rw [weight, one_mul]
    simp only [Stage, event_nil, Set.univ_inter]
  | cons d xs ih =>
    have hd : (0 : ℝ) < denom L xs d := by exact_mod_cast hp.2
    rw [weight, mul_assoc, one_div, ← div_eq_inv_mul, eq_div_iff hd.ne', mul_comm, ← ih hv.1 hp.1]
    exact_mod_cast step_card_eq h hv

end Papers.Shared.Listed
