module

public import Papers.Shared.Probability.BijectionLocalLemma
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

open MeasureTheory

variable {J : Type*} {P V : J → Type*} {L : ∀ a, P a → Finset (V a)}
variable {d : Assignment P V} {xs : List (Assignment P V)} {σ τ : Sample L}

/-- Uniform independent list entries, with repetitions allowed. -/
abbrev Draw (L : ∀ a, P a → Finset (V a)) := ∀ p : Sigma P, ↥(L p.1 p.2)

def drawEvent (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V)) :
    Set (Draw L) := {f | ∀ d ∈ xs, (f d.pos).val = d.y}

def sectionAt (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V))
    (p : Sigma P) : Set ↥(L p.1 p.2) :=
  {y | ∀ d ∈ xs, d.pos = p → d.val = (⟨p.1, y.val⟩ : Sigma V)}

theorem draw_rectangle (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V)) :
    drawEvent L xs = {f : Draw L | ∀ p, f p ∈ sectionAt L xs p} := by
  ext f
  constructor
  · intro hf p d hd he
    subst p
    exact congrArg (Sigma.mk d.a) (hf d hd).symm
  · intro hf d hd
    have h := hf d.pos d hd rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2.symm

theorem section_unused {p : Sigma P} (hp : p ∉ positions xs) :
    sectionAt L xs p = Set.univ := by
  ext y
  exact iff_of_true (fun d hd he => False.elim (hp (he ▸ mem_positions hd))) trivial

theorem section_other {p : Sigma P} (hp : p ≠ d.pos) :
    sectionAt L (d :: xs) p = sectionAt L xs p := by
  ext y
  simp [sectionAt, Ne.symm hp]

theorem section_single (hv : Valid L (d :: xs)) :
    sectionAt L (d :: xs) d.pos = {⟨d.y, hv.2.2.2⟩} := by
  ext y
  constructor
  · intro h
    have he := h d (by simp) rfl
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2.symm)
  · intro h c hc eq
    rcases List.mem_cons.mp hc with rfl | hc
    · change y = _ at h
      rw [h]
      rfl
    · exact False.elim (hv.2.1 (eq ▸ mem_positions hc))

def drawWeight (L : ∀ a, P a → Finset (V a)) : List (Assignment P V) → ℝ
  | [] => 1
  | d :: xs => (1 / ((L d.a d.x).card : ℝ)) * drawWeight L xs

theorem drawWeight_nonneg (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V)) :
    0 ≤ drawWeight L xs := by
  induction xs with
  | nil => simp [drawWeight]
  | cons d xs ih =>
    rw [drawWeight]
    positivity

theorem resources_card (xs : List (Assignment P V)) : (resources xs).card ≤ 2 * xs.length := by
  rw [resources, Finset.card_disjSum, two_mul]
  exact Nat.add_le_add ((List.toFinset_card_le _).trans_eq (List.length_map _))
    ((List.toFinset_card_le _).trans_eq (List.length_map _))

theorem resources_nonempty (h : xs ≠ []) : (resources xs).Nonempty := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons d xs =>
    exact ⟨Sum.inl d.pos, Finset.inl_mem_disjSum.mpr (mem_positions (by simp))⟩

variable [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]

/-- The loss from restricted and previously used positions is at most half the list. -/
def HalfLoss (L : ∀ a, P a → Finset (V a)) : List (Assignment P V) → Prop
  | [] => True
  | d :: xs => HalfLoss L xs ∧
      2 * ((restricted (L d.a)).card + (earlier xs d.a).card) ≤ (L d.a d.x).card

theorem weight_le_pow_mul (hp : Positive L xs) (hh : HalfLoss L xs) :
    weight L xs ≤ 2 ^ xs.length * drawWeight L xs := by
  induction xs with
  | nil => simp [weight, drawWeight]
  | cons d xs ih =>
    have hd : 0 < denom L xs d := hp.2
    have hl : 0 < (L d.a d.x).card := by unfold denom at hd; omega
    have hd' : (0 : ℝ) < denom L xs d := by exact_mod_cast hd
    have hl' : (0 : ℝ) < (L d.a d.x).card := by exact_mod_cast hl
    have hle : (L d.a d.x).card ≤ 2 * denom L xs d := by
      have := hh.2
      unfold denom
      omega
    have hfac : 1 / (denom L xs d : ℝ) ≤ 2 / (L d.a d.x).card := by
      rw [div_le_div_iff₀ hd' hl', one_mul]
      exact_mod_cast hle
    rw [weight, drawWeight, List.length_cons, pow_succ]
    calc
      _ ≤ (2 / (L d.a d.x).card) * (2 ^ xs.length * drawWeight L xs) := by
        apply (mul_le_mul_of_nonneg_left (ih hp.1 hh.1) (by positivity :
          0 ≤ 1 / (denom L xs d : ℝ))).trans
        exact mul_le_mul_of_nonneg_right hfac
          (mul_nonneg (by positivity) (drawWeight_nonneg _ _))
      _ = _ := by ring

variable [Fintype J]

theorem draw_probability (hv : Valid L xs) (hn : ∀ a x, (L a x).Nonempty) :
    (law (Draw L)).real (drawEvent L xs) = drawWeight L xs := by
  let g (ys : List (Assignment P V)) (p : Sigma P) :=
    (law ↥(L p.1 p.2)).real (sectionAt L ys p)
  have hu (ys : List (Assignment P V)) (p : Sigma P) (hp : p ∉ positions ys) :
      g ys p = 1 := by
    have : Nonempty ↥(L p.1 p.2) := (hn _ _).to_subtype
    unfold g
    rw [section_unused hp, probReal_univ]
  rw [draw_rectangle, law_rectangle]
  change ∏ p, g xs p = _
  induction xs with
  | nil =>
    rw [drawWeight]
    exact Finset.prod_eq_one (fun p _ => hu [] p (by simp [positions]))
  | cons d xs ih =>
    have h1 : g (d :: xs) d.pos = 1 / ((L d.a d.x).card : ℝ) := by
      unfold g
      rw [section_single hv, ← Finset.coe_singleton, law_finset, Finset.card_singleton,
        Nat.cast_one, Fintype.card_coe]
      rfl
    have h2 := hu xs d.pos hv.2.1
    have h3 : ∏ p ∈ Finset.univ.erase d.pos, g (d :: xs) p =
        ∏ p ∈ Finset.univ.erase d.pos, g xs p := by
      apply Finset.prod_congr rfl
      intro p hp
      unfold g
      rw [section_other (Finset.mem_erase.mp hp).1]
    rw [drawWeight, ← ih hv.1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d.pos),
      ← Finset.mul_prod_erase _ (g xs) (Finset.mem_univ d.pos), h1, h2, one_mul, h3]

theorem weight_le_sixteen (hv : Valid L xs) (hp : Positive L xs) (hh : HalfLoss L xs)
    (hl : xs.length ≤ 4) (hn : ∀ a x, (L a x).Nonempty) :
    weight L xs ≤ 16 * (law (Draw L)).real (drawEvent L xs) := by
  rw [draw_probability hv hn]
  apply (weight_le_pow_mul hp hh).trans
  apply mul_le_mul_of_nonneg_right _ (drawWeight_nonneg _ _)
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl).trans (by norm_num)

omit [Fintype J] in
theorem positive_of_half (hn : ∀ a x, (L a x).Nonempty) (hh : HalfLoss L xs) :
    Positive L xs := by
  induction xs with
  | nil => exact True.intro
  | cons d xs ih =>
    refine ⟨ih hh.1, ?_⟩
    have hl := Finset.card_pos.mpr (hn d.a d.x)
    have := hh.2
    unfold denom
    omega

/-- Section 9: charge each position and value using independent list probabilities. -/
theorem exists_avoiding_four {ι : Type*} [Fintype ι] {F : ι → List (Assignment P V)}
    {η : ℝ} (hc : ∀ a, Fintype.card (P a) = Fintype.card (V a))
    (hr : ∀ a x, (restricted (L a)).card < (L a x).card)
    (hv : ∀ i, Valid L (F i)) (hh : ∀ i, HalfLoss L (F i))
    (hne : ∀ i, F i ≠ []) (hlen : ∀ i, (F i).length ≤ 4)
    (hη : 0 ≤ η) (hsmall : 8 * 16 * η ≤ 1 / 4)
    (hw : ∀ a, resourceWeight (resources ∘ F)
      (fun i => (law (Draw L)).real (drawEvent L (F i))) a ≤ η) :
    ∃ σ : Sample L, ∀ i, σ ∉ event L (F i) := by
  let p (i : ι) := (law (Draw L)).real (drawEvent L (F i))
  have hn : ∀ a x, (L a x).Nonempty :=
    fun a x => Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt (hr a x))
  have hp (i : ι) := positive_of_half hn (hh i)
  refine exists_avoiding_of_resources (p := fun i => 16 * p i) (r := 8) (η := 16 * η)
    hc hr hv hp (fun i => weight_le_sixteen (hv i) (hp i) (hh i) (hlen i) hn) ?_
      (by positivity) ?_ ?_ ?_
  · intro i
    obtain ⟨a, ha⟩ := resources_nonempty (hne i)
    have hb : p i ≤ η := (weight_le_resourceWeight (R := resources ∘ F)
      (p := p) (fun _ => measureReal_nonneg) ha).trans (hw a)
    linarith
  · norm_num
    linarith
  · intro i
    exact (resources_card _).trans (Nat.mul_le_mul_left 2 (hlen i))
  · intro a
    unfold resourceWeight
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hw a) (by norm_num)

end Papers.Shared.Listed
