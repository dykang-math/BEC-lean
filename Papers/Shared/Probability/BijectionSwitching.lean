module

public import Papers.Shared.Probability.BijectionEvents

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

variable {J : Type*} {P V : J → Type*} {L : ∀ a, P a → Finset (V a)}
variable {d : Assignment P V} {xs : List (Assignment P V)} {σ τ : Sample L}

variable {w : V d.a}

/-- A relation avoids choosing any default output for an inadmissible swap. -/
def Swapped (σ τ : Sample L) (d : Assignment P V) (w : V d.a) : Prop :=
  (∀ x, (τ d.a).val x = Equiv.swap d.y w ((σ d.a).val x)) ∧
    ∀ b, b ≠ d.a → τ b = σ b

theorem exists_swapped (σ : Sample L) (d : Assignment P V) (w : V d.a)
    (hs : ∀ x, Equiv.swap d.y w ((σ d.a).val x) ∈ L d.a x) :
    ∃ τ, Swapped σ τ d w := by
  let e : Allowed (L d.a) := ⟨(σ d.a).val.trans (Equiv.swap d.y w), hs⟩
  refine ⟨Function.update σ d.a e, ?_, ?_⟩
  · intro x
    rw [Function.update_self]
    rfl
  · intro b hb
    exact Function.update_of_ne hb _ _

theorem Swapped.symm (h : Swapped σ τ d w) : Swapped τ σ d w := by
  refine ⟨fun x => ?_, fun b hb => (h.2 b hb).symm⟩
  rw [h.1, Equiv.swap_apply_self]

theorem Swapped.unique {υ : Sample L} (h : Swapped σ τ d w) (k : Swapped σ υ d w) :
    τ = υ := by
  funext b
  by_cases hb : b = d.a
  · subst b
    apply Subtype.ext
    exact Equiv.ext (fun x => (h.1 x).trans (k.1 x).symm)
  · exact (h.2 b hb).trans (k.2 b hb).symm

theorem swapped_self (σ : Sample L) (d : Assignment P V) : Swapped σ σ d d.y := by
  exact ⟨fun x => by rw [Equiv.swap_self]; rfl, fun _ _ => rfl⟩

theorem Swapped.output (h : Swapped σ τ d w) (hd : Holds σ d) :
    (τ d.a).val d.x = w := by
  rw [h.1, show (σ d.a).val d.x = d.y from hd, Equiv.swap_apply_left]

theorem Swapped.other (h : Swapped σ τ d w) {c : Assignment P V} (hc : c.a ≠ d.a) :
    Holds τ c ↔ Holds σ c := by
  unfold Holds
  rw [h.2 c.a hc]

/-- A newly true assignment must use the prescribed position or the prescribed value. -/
theorem Swapped.pullBack (h : Swapped σ τ d w) (hd : Holds σ d) {c : Assignment P V}
    (hx : c.pos ≠ d.pos) (hy : c.val ≠ d.val) (hc : Holds τ c) : Holds σ c := by
  obtain ⟨b, x, y⟩ := c
  by_cases hb : b = d.a
  · subst b
    change (τ d.a).val x = y at hc
    change (σ d.a).val x = y
    have hn : (σ d.a).val x ≠ d.y := by
      intro he
      have he' := (σ d.a).val.injective (he.trans (Eq.symm hd))
      subst x
      exact hx rfl
    have hw : (σ d.a).val x ≠ w := by
      intro he
      rw [h.1, he, Equiv.swap_apply_right] at hc
      subst y
      exact hy rfl
    rwa [h.1, Equiv.swap_apply_of_ne_of_ne hn hw] at hc
  · exact (h.other hb).mp hc

section

variable [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]

def blocked (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V)) (a : J) :=
  restricted (L a) ∪ earlier xs a

def candidates (σ : Sample L) (xs : List (Assignment P V)) (d : Assignment P V) :=
  L d.a d.x \ (blocked L xs d.a).image (σ d.a).val

theorem candidate_card_add (σ : Sample L) (xs : List (Assignment P V)) (d : Assignment P V) :
    (L d.a d.x).card ≤ (candidates σ xs d).card +
      (restricted (L d.a)).card + (earlier xs d.a).card := by
  let B := (blocked L xs d.a).image (σ d.a).val
  have hi : (L d.a d.x ∩ B).card ≤ (restricted (L d.a)).card + (earlier xs d.a).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_image_le.trans (Finset.card_union_le _ _))
  have he : (candidates σ xs d).card + (L d.a d.x ∩ B).card = (L d.a d.x).card :=
    Finset.card_sdiff_add_card_inter _ _
  omega

theorem candidate_card (σ : Sample L) (xs : List (Assignment P V)) (d : Assignment P V) :
    denom L xs d ≤ (candidates σ xs d).card := by
  unfold denom
  have := candidate_card_add σ xs d
  omega

theorem candidate_ne (hw : w ∈ candidates σ xs d) {x : P d.a}
    (hx : x ∈ blocked L xs d.a) : (σ d.a).val x ≠ w :=
  fun he => (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨x, hx, he⟩)

theorem candidate_source (hw : w ∈ candidates σ xs d) :
    L d.a ((σ d.a).val.symm w) = Finset.univ ∧
      (σ d.a).val.symm w ∉ earlier xs d.a := by
  have hn : (σ d.a).val.symm w ∉ blocked L xs d.a :=
    fun hx => candidate_ne hw hx (Equiv.apply_symm_apply _ _)
  simpa [blocked, mem_restricted] using hn

theorem candidate_safe (hd : Holds σ d) (hw : w ∈ candidates σ xs d) :
    ∀ x, Equiv.swap d.y w ((σ d.a).val x) ∈ L d.a x := by
  intro x
  by_cases hv : (σ d.a).val x = d.y
  · have he := (σ d.a).val.injective (hv.trans (Eq.symm hd))
    subst x
    rw [hv, Equiv.swap_apply_left]
    exact (Finset.mem_sdiff.mp hw).1
  by_cases he : (σ d.a).val x = w
  · have hu := (candidate_source hw).1
    rw [← he, Equiv.symm_apply_apply] at hu
    rw [hu]
    exact Finset.mem_univ _
  rw [Equiv.swap_apply_of_ne_of_ne hv he]
  exact (σ d.a).property x

theorem Swapped.preserve (h : Swapped σ τ d w) (hd : Holds σ d)
    (hw : w ∈ candidates σ xs d) (hx : d.pos ∉ positions xs)
    (hs : σ ∈ event L xs) : τ ∈ event L xs := by
  rintro ⟨b, x, y⟩ hc
  have he := hs _ hc
  by_cases hb : b = d.a
  · subst b
    have hm := mem_positions hc
    have hn : (σ d.a).val x ≠ d.y := by
      intro eq
      have eq' := (σ d.a).val.injective (eq.trans (Eq.symm hd))
      subst x
      exact hx hm
    have hw' := candidate_ne hw (x := x) (Finset.mem_union_right _ (mem_earlier.mpr hm))
    change (τ d.a).val x = y
    rw [h.1, Equiv.swap_apply_of_ne_of_ne hn hw']
    exact he
  · exact (h.other hb).mpr he

end

/-- Closure under the particular switches needed while revealing each prescription. -/
def Stable (A : Set (Sample L)) (d : Assignment P V) : Prop :=
  ∀ ⦃σ τ : Sample L⦄ ⦃w : V d.a⦄, Swapped σ τ d w → Holds σ d → σ ∈ A → τ ∈ A

theorem stable_avoid {ι : Type*} {F : ι → List (Assignment P V)} {i : ι} {S : Finset ι}
    (hi : i ∉ S) (hn : ∀ j ∈ S, ¬ (graph F).Adj i j) (hd : d ∈ F i) :
    Stable (avoidEvents (event L ∘ F) S) d := by
  intro σ τ w h hs ha j hj ht
  apply ha j hj
  intro c hc
  have hne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
  apply h.pullBack hs _ _ (ht c hc)
  · exact fun he => hn j hj ((graph_adj F i j).mpr
      ⟨hne, Or.inl ⟨d.pos, mem_positions hd, he ▸ mem_positions hc⟩⟩)
  · exact fun he => hn j hj ((graph_adj F i j).mpr
      ⟨hne, Or.inr ⟨d.val, mem_values hd, he ▸ mem_values hc⟩⟩)

end Papers.Shared.Listed
