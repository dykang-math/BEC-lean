module

public import Papers.Shared.GraphTheory.ListSchedule

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} {R : SimpleGraph I} {X S : Finset V} {T : Finset I}
  {L : V → Finset I} {r : V → ℕ} {f f' : V → I} {b w : I → ℕ}
  {i j : I} {x y : V} {m d h : ℕ}

omit [Fintype V] [Fintype I] in
theorem mem_before : y ∈ before G X r x ↔ y ∈ X ∧ G.Adj x y ∧ r y < r x :=
  Finset.mem_filter

def ripple (k d h : ℕ) := k^2*(d+1)^h

def population {V I : Type} (X : Finset V) (f : V → I) (T : Finset I) :=
  (X.filter fun x => f x ∈ T).card

theorem Schedule.stability [DecidableRel G.Adj] (a : Schedule G R X r L m h)
    (hd : G.maxDegree ≤ d) (hw : ∀ j, b j ≤ w j ∧ w j ≤ b j + Fintype.card I)
    (hf : ∀ x ∈ X, Best G R X r L b f x) (hf' : ∀ x ∈ X, Best G R X r L w f' x) :
    ∃ S : Finset V, S.card ≤ ripple (Fintype.card I) d h ∧
      ∀ x ∈ X, x ∉ S → f x = f' x := by
  obtain ⟨B,hB,hs⟩ := score_changes V hw
  have stable (k : ℕ) : ∃ S : Finset V, S.card ≤ ripple (Fintype.card I) d k ∧
      B ⊆ S ∧ ∀ x ∈ X, r x < k → x ∉ S → f x = f' x := by
    induction k with
    | zero => exact ⟨B,by simpa [ripple] using hB,Finset.Subset.refl _,by simp⟩
    | succ k ih =>
      obtain ⟨S,hS,hsub,hh⟩ := ih
      let U := S ∪ S.biUnion fun y => G.neighborFinset y
      have hs' : S ⊆ U := Finset.subset_union_left
      refine ⟨U,?_,hsub.trans hs',fun x hx hr hxu => ?_⟩
      · have hc := Finset.card_biUnion_le.trans (Finset.sum_le_sum
          (s := S) fun y _ => show (G.neighborFinset y).card ≤ d from
            (G.degree_le_maxDegree _).trans hd)
        rw [Finset.sum_const,smul_eq_mul] at hc
        have hlim := Nat.mul_le_mul_right (d+1) hS
        rw [ripple, mul_assoc,← pow_succ,mul_add,mul_one] at hlim
        unfold ripple
        exact (Finset.card_union_le _ _).trans (by omega)
      have he : options G R X r L f x = options G R X r L f' x := by
        apply options_congr
        intro y hy
        obtain ⟨hy,hxy,hr'⟩ := mem_before.mp hy
        exact hh _ hy (by omega) fun hys => hxu (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨y,hys,(G.mem_neighborFinset _ _).mpr hxy.symm⟩))
      obtain ⟨h₁,h₂⟩ := hf x hx
      obtain ⟨h₃,h₄⟩ := hf' x hx
      exact hs x (fun e => hxu (hs' (hsub e))) _ _ (h₂ _ (he.symm ▸ h₃)) (h₄ _ (he ▸ h₁))
  obtain ⟨S,hS,_,hs⟩ := stable h
  exact ⟨S,hS,fun x hx => hs x hx (a.levels x hx)⟩

omit [Fintype V] [Fintype I] in
theorem population_le (hf : ∀ x ∈ X, x ∉ S → f x = f' x) (T : Finset I) :
    population X f T ≤ population X f' T + S.card := by
  unfold population
  apply le_trans _ (Finset.card_union_le _ S)
  refine Finset.card_le_card (fun x hx => ?_)
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  by_cases h : x ∈ S
  · exact Finset.mem_union_right _ h
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hf x hx h ▸ he⟩)

theorem Schedule.preferred (a : Schedule G R X r L m h) (hc : Cut b (spread V I) T)
    (hf : ∀ x ∈ X, Best G R X r L b f x) :
    (forced G X r L m T).card ≤ population X f T := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,ht⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,hi,he⟩ := a.available f x ht
  exact Finset.mem_filter.mpr ⟨hx,Classical.byContradiction fun hn =>
    (hc.prefer x hi hn).not_ge ((hf x hx).2 i he)⟩

end Papers.Shared.Balance
