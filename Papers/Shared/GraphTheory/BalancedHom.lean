module

public import Papers.Shared.GraphTheory.ListLocality

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} {R : SimpleGraph I} {X S : Finset V} {T : Finset I}
  {L : V → Finset I} {r : V → ℕ} {f f' : V → I} {b w : I → ℕ}
  {i j : I} {x y : V} {m d h : ℕ}

omit [Fintype V] [Fintype I] in
theorem sum_population (X : Finset V) (f : V → I) (T : Finset I) :
    ∑ i ∈ T, (population X f {i} : ℝ) = population X f T := by
  rw [← Nat.cast_sum]
  unfold population
  have h (i : I) : (X.filter fun x => f x ∈ ({i} : Finset I)) = X.filter fun x => f x = i := by
    ext; simp
  simp only [h,Finset.sum_card_fiberwise_eq_card_filter X T f]

omit [Fintype V] in
theorem population_total (X : Finset V) (f : V → I) :
    ∑ i, (population X f {i} : ℝ) = X.card := by
  rw [sum_population]
  simp [population]

/-- Balance list homomorphisms up to an additive error independent of
    the guest order. The forcing counts use only the lists and schedule. -/
theorem balanced_hom [Nonempty I] [DecidableRel G.Adj] (a : Schedule G R X r L m h)
    (hd : G.maxDegree ≤ d) (target : I → ℝ) (ht : (X.card:ℝ) ≤ ∑ i, target i)
    (hc : ∀ T : Finset I, T.Nonempty → (∃ j, j ∉ T) →
      ∑ i ∈ T, (target i + ripple (Fintype.card I) d h) <
        ((forced G X r L m T).card:ℝ)) :
    ∃ f : V → I, (∀ x ∈ X, f x ∈ L x) ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → R.Adj (f x) (f y)) ∧
      ∀ i, (population X f {i}:ℝ) ≤ target i + ripple (Fintype.card I) d h := by
  choose φ hφ using a.optimize
  let load (b : I → ℕ) (i : I) := (population X (φ b) {i}:ℝ)
  have hl (b) : ∃ i, load b i ≤ target i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
      ((population_total X (φ b)).le.trans ht)
    exact ⟨i,hi⟩
  obtain ⟨b,hb⟩ := balanced_choice load target (spread V I) (ripple (Fintype.card I) d h)
    hl (fun b w hw i => by
      obtain ⟨S,hs,h⟩ := a.stability hd hw (hφ b) (hφ w)
      unfold load
      exact_mod_cast ((population_le h {i}).trans (Nat.add_le_add_left hs _)) )
    (fun b T hT => by
      apply Finset.exists_lt_of_sum_lt
      unfold load
      rw [sum_population]
      exact (hc T hT.some hT.other).trans_le (Nat.cast_le.mpr (a.preferred hT (hφ b))))
  have hmem (x) (hx : x ∈ X) := mem_options.mp (hφ b x hx).1
  refine ⟨φ b,fun x hx => (hmem x hx).1,?_,hb⟩
  intro x hx y hy e
  rcases lt_or_gt_of_ne (a.proper _ hx _ hy e) with hxy|hyx
  · exact ((hmem _ hy).2 _ hx e.symm hxy).symm
  exact (hmem _ hx).2 _ hy e hyx

end Papers.Shared.Balance
