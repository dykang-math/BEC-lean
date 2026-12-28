module

public import Papers.Shared.Probability.DrawTail

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical
open Papers.Shared.PermutationStats

variable {Ω V I : Type*} [Fintype Ω] {p : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}
  {m : ℕ} {d : Ω → Fin m → V} {S Z : Finset V} {P : ℝ} {W : Type*} [Fintype W] [Fintype V] {s K : ℝ}

/-- Tests, neighborhoods of original vertices, and the vertices already bearing
an adjacent color. Auxiliary vertices may be present in the draw space V. -/
structure Watch (V W : Type*) where
  tests : Finset (Finset V)
  nbr : W → Finset V
  marked : Finset W

def Watch.failures (w : Watch V W) (s : ℝ) (y : Fin m → V) :=
  Finset.univ.filter fun x => fails s (w.nbr x) y

def Watch.passes (w : Watch V W) (s K : ℝ) (y : Fin m → V) :=
  (∀ Z ∈ w.tests, ¬ fails s Z y) ∧
    ((w.failures s y).card : ℝ) ≤ (s^8)⁻¹*K ∧
    ∀ x ∈ w.marked, ¬ fails s (w.nbr x) y

variable {w : Watch V W}

omit [Fintype V] [Fintype W] in
theorem Law.union_budget (p : Law Ω) (A : Finset I) (b : ℝ) (U : I → Ω → Prop)
    (hu : ∀ i ∈ A, p.prob (U i) ≤ b) :
    p.prob (fun ω => ∃ i ∈ A, U i ω) ≤ A.card*b :=
  (p.prob_exists A U).trans ((Finset.sum_le_sum hu).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

omit [Fintype V] in
theorem Watch.many (hs : 0 < s) (hk : 0 < K)
    (hn : ∀ x, p.prob (fun ω => fails s (w.nbr x) (d ω)) ≤ rareBound s) :
    p.prob (fun ω => (s^8)⁻¹*K < ((w.failures s (d ω)).card : ℝ)) ≤
      (s^8 * Fintype.card W / K)*rareBound s := by
  have he := p.count_bound (a := (s^8)⁻¹*K) Finset.univ
    (fun x ω => fails s (w.nbr x) (d ω)) (fun x _ => hn x)
  rw [Finset.card_univ] at he
  apply le_of_mul_le_mul_left _ (show 0 < (s^8)⁻¹*K by positivity)
  apply he.trans_eq
  have hj : K * (s^8 * Fintype.card W / K) = s^8 * Fintype.card W :=
    mul_div_cancel₀ _ hk.ne'
  rw [mul_assoc (s^8)⁻¹,← mul_assoc K,hj,← mul_assoc,← mul_assoc,inv_mul_cancel₀
    (pow_pos hs _).ne',one_mul]

omit [Fintype V] in
theorem Watch.miss (hs : 0 < s) (hk : 0 < K)
    (hn : ∀ x, p.prob (fun ω => fails s (w.nbr x) (d ω)) ≤ rareBound s)
    (ht : ∀ Z ∈ w.tests, p.prob (fun ω => fails s Z (d ω)) ≤ rareBound s) :
    p.prob (fun ω => ¬ w.passes s K (d ω)) ≤
      (w.tests.card + s^8 * Fintype.card W / K + w.marked.card)*rareBound s := by
  let A := fun ω => ∃ Z ∈ w.tests, fails s Z (d ω)
  let B := fun ω => (s^8)⁻¹*K < ((w.failures s (d ω)).card : ℝ)
  let C := fun ω => ∃ x ∈ w.marked, fails s (w.nbr x) (d ω)
  have hc : p.prob (fun ω => ¬ w.passes s K (d ω)) ≤ p.prob (fun ω => (A ω ∨ B ω) ∨ C ω) := by
    apply p.prob_mono
    intro ω _ hh
    unfold Watch.passes at hh
    push Not at hh
    by_cases ha : A ω
    · exact Or.inl (Or.inl ha)
    by_cases hb : B ω
    · exact Or.inl (Or.inr hb)
    exact Or.inr (hh (fun Z hz hf => ha ⟨Z,hz,hf⟩) (le_of_not_gt hb))
  rw [add_mul,add_mul]
  apply hc.trans
  apply (p.prob_union _ C).trans
  exact add_le_add ((p.prob_union A B).trans (add_le_add
    (p.union_budget _ _ (fun Z ω => fails s Z (d ω)) ht) (Watch.many hs hk hn)))
    (p.union_budget _ _ (fun x ω => fails s (w.nbr x) (d ω)) (fun x _ => hn x))

end Papers.Shared.Draws
