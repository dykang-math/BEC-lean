module

public import Papers.Shared.Probability.BijectionCounting

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

open MeasureTheory

variable {J : Type*} {P V : J → Type*} {L : ∀ a, P a → Finset (V a)}
variable {d : Assignment P V} {xs : List (Assignment P V)} {σ τ : Sample L}

variable [∀ a, Fintype (P a)] [∀ a, Fintype (V a)]

theorem full_positive (h : Full L) (hc : ∀ a, Fintype.card (P a) = Fintype.card (V a))
    (hv : Valid L xs) : Positive L xs := by
  induction xs with
  | nil => exact True.intro
  | cons d xs ih =>
    refine ⟨ih hv.1, ?_⟩
    have hx : d.x ∉ earlier xs d.a := fun hx => hv.2.1 (mem_earlier.mp hx)
    have ht := Finset.card_le_univ (insert d.x (earlier xs d.a))
    rw [Finset.card_insert_of_notMem hx, hc] at ht
    rw [denom, h, restricted_eq_empty h, Finset.card_univ, Finset.card_empty]
    omega

theorem law_card {Ω : Type*} [Fintype Ω] (s : Set Ω) [Fintype s] :
    (law Ω).real s = (Fintype.card s : ℝ) / Fintype.card Ω := by
  rw [law_real]
  congr 3
  exact Subsingleton.elim _ _

variable [Fintype J]

theorem event_inter_le (hv : Valid L xs) (hp : Positive L xs)
    {A : Set (Sample L)} (hs : ∀ d ∈ xs, Stable A d) :
    (law (Sample L)).real (event L xs ∩ A) ≤ weight L xs * (law (Sample L)).real A := by
  rw [law_card, law_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (stage_card_le hv hp hs) (by positivity)

theorem event_prob_full [Nonempty (Sample L)] (h : Full L)
    (hv : Valid L xs) (hp : Positive L xs) :
    (law (Sample L)).real (event L xs) = weight L xs := by
  have hi : (law (Sample L)).real (event L xs ∩ Set.univ) =
      weight L xs * (law (Sample L)).real Set.univ := by
    rw [law_card, law_card, ← mul_div_assoc]
    exact congrArg (fun z : ℝ => z / Fintype.card (Sample L)) (stage_card_full h hv hp)
  rwa [Set.inter_univ, probReal_univ, mul_one] at hi

variable {ι : Type*} {F : ι → List (Assignment P V)}

theorem product_bound (hv : ∀ i, Valid L (F i)) (hp : ∀ i, Positive L (F i)) :
    @LopsidedProductBound _ _ ⊤ (law (Sample L)) (event L ∘ F) (graph F) (weight L ∘ F) := by
  intro i S hi hn
  exact event_inter_le (hv i) (hp i) fun _ hd => stable_avoid hi hn hd

theorem conditional_bound [Nonempty (Sample L)]
    (hv : ∀ i, Valid L (F i)) (hp : ∀ i, Positive L (F i)) :
    @LopsidedCondition _ _ ⊤ (law (Sample L)) (event L ∘ F) (graph F) (weight L ∘ F) := by
  let : MeasurableSpace (Sample L) := ⊤
  exact (lopsidedCondition_iff_productBound (μ := law (Sample L)) (E := event L ∘ F)
    (fun _ => trivial)).mpr (product_bound hv hp)

theorem conditional_ratio (hv : ∀ i, Valid L (F i)) (hp : ∀ i, Positive L (F i))
    {i : ι} {S : Finset ι} (hi : i ∉ S) (hn : ∀ j ∈ S, ¬ (graph F).Adj i j)
    (ha : 0 < (law (Sample L)).real (avoidEvents (event L ∘ F) S)) :
    (law (Sample L)).real (event L (F i) ∩ avoidEvents (event L ∘ F) S) /
      (law (Sample L)).real (avoidEvents (event L ∘ F) S) ≤ weight L (F i) :=
  (div_le_iff₀ ha).mpr (product_bound hv hp i S hi hn)

theorem product_bound_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ι → Set Ω} {G : SimpleGraph ι} {p q : ι → ℝ}
    (h : LopsidedProductBound μ E G p) (hle : ∀ i, p i ≤ q i) :
    LopsidedProductBound μ E G q := by
  intro i S hi hn
  exact (h i S hi hn).trans (mul_le_mul_of_nonneg_right (hle i) measureReal_nonneg)

variable [Fintype ι]

theorem exists_avoiding (hc : ∀ a, Fintype.card (P a) = Fintype.card (V a))
    (hr : ∀ a x, (restricted (L a)).card < (L a x).card)
    (hv : ∀ i, Valid L (F i)) (hp : ∀ i, Positive L (F i))
    (hq : ∀ i, weight L (F i) ≤ 1 / 4)
    (hs : ∀ i, ∑ j ∈ (graph F).neighborFinset i, weight L (F j) ≤ 1 / 4) :
    ∃ σ : Sample L, ∀ i, σ ∉ event L (F i) := by
  let : MeasurableSpace (Sample L) := ⊤
  have := sample_nonempty L hc hr
  exact exists_avoiding_all (μ := law (Sample L)) (E := event L ∘ F)
    (fun _ => trivial) (conditional_bound hv hp) hq hs

def resources (xs : List (Assignment P V)) := (positions xs).disjSum (values xs)

/-- Allow any larger valid envelope, for example the one used in Section 9. -/
theorem exists_avoiding_of_resources {r : ℕ} {η : ℝ} {p : ι → ℝ}
    (hc : ∀ a, Fintype.card (P a) = Fintype.card (V a))
    (hr : ∀ a x, (restricted (L a)).card < (L a x).card)
    (hv : ∀ i, Valid L (F i)) (hp : ∀ i, Positive L (F i))
    (hle : ∀ i, weight L (F i) ≤ p i) (hq : ∀ i, p i ≤ 1 / 4)
    (hη : 0 ≤ η) (hsmall : (r : ℝ) * η ≤ 1 / 4)
    (hsize : ∀ i, (resources (F i)).card ≤ r)
    (hw : ∀ a, resourceWeight (resources ∘ F) p a ≤ η) :
    ∃ σ : Sample L, ∀ i, σ ∉ event L (F i) := by
  let : MeasurableSpace (Sample L) := ⊤
  have := sample_nonempty L hc hr
  have hb := product_bound_mono (μ := law (Sample L)) (product_bound hv hp) hle
  have h := (lopsidedCondition_iff_productBound (μ := law (Sample L))
    (E := event L ∘ F) (fun _ => trivial)).mpr hb
  have hpos := lopsided_local_lemma_of_resource_bounds (μ := law (Sample L))
    (E := event L ∘ F) (fun _ => trivial) h hq hη hsmall
    (fun i j hij => ((resourceGraph_adj (resources ∘ F) i j).mp hij).2) hsize hw
  have hn : (avoidEvents (event L ∘ F) Finset.univ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨σ, hσ⟩ := hn
  exact ⟨σ, fun i => hσ i (Finset.mem_univ i)⟩

end Papers.Shared.Listed
