module

public import Papers.Shared.Combinatorics.PriorityScores
public import Papers.Shared.GraphTheory.Nonneighbors

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

/-- The predecessors of a vertex in a bounded-height schedule. -/
def before {V : Type} (G : SimpleGraph V) (X : Finset V) (r : V → ℕ) (x : V) :=
  X.filter fun y => G.Adj x y ∧ r y < r x

def forced {V I : Type} (G : SimpleGraph V) (X : Finset V) (r : V → ℕ)
    (L : V → Finset I) (m : ℕ) (T : Finset I) :=
  X.filter fun x => (before G X r x).card*m < (T ∩ L x).card

def options {V I : Type} (G : SimpleGraph V) (R : SimpleGraph I) (X : Finset V)
    (r : V → ℕ) (L : V → Finset I) (f : V → I) (x : V) :=
  commonIn R ((before G X r x).image f) (L x)

structure Schedule {V I : Type} (G : SimpleGraph V) (R : SimpleGraph I)
    (X : Finset V) (r : V → ℕ) (L : V → Finset I) (m h : ℕ) : Prop where
  levels : ∀ x ∈ X, r x < h
  proper : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → r x ≠ r y
  room : ∀ x ∈ X, (before G X r x).card*m < (L x).card
  dense : ∀ i S, miss R i S ≤ m

def Best {V I : Type} [Fintype V] [Fintype I] (G : SimpleGraph V) (R : SimpleGraph I)
    (X : Finset V) (r : V → ℕ) (L : V → Finset I) (b : I → ℕ) (f : V → I) (x : V) : Prop :=
  f x ∈ options G R X r L f x ∧ ∀ j ∈ options G R X r L f x, score b x j ≤ score b x (f x)

variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} {R : SimpleGraph I} {X S : Finset V} {T : Finset I}
  {L : V → Finset I} {r : V → ℕ} {f f' : V → I} {b w : I → ℕ}
  {i j : I} {x y : V} {m d h : ℕ}

omit [Fintype V] [Fintype I] in
theorem mem_options : i ∈ options G R X r L f x ↔
    i ∈ L x ∧ ∀ y ∈ X, G.Adj x y → r y < r x → R.Adj i (f y) := by
  rw [options,mem_commonIn]
  simp [before]
  grind

omit [Fintype V] [Fintype I] in
theorem options_congr (he : ∀ y ∈ before G X r x, f y = f' y) :
    options G R X r L f x = options G R X r L f' x := by
  rw [options,options,Finset.image_congr he]

omit [Fintype V] [Fintype I] in
theorem Schedule.available (a : Schedule G R X r L m h) (f : V → I) (x : V)
    (ht : (before G X r x).card*m < (T ∩ L x).card) :
    ∃ i ∈ T, i ∈ options G R X r L f x := by
  have hh := common_lower_uniform R (U := (before G X r x).image f) (S := T ∩ L x)
    (m := m) (fun i _ => a.dense i _)
  have hc := Nat.mul_le_mul_right m (Finset.card_image_le (s := before G X r x) (f := f))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show
    0 < (commonIn R ((before G X r x).image f) (T ∩ L x)).card by omega)
  obtain ⟨hi,he⟩ := mem_commonIn.mp hi
  exact ⟨i,(Finset.mem_inter.mp hi).1,mem_commonIn.mpr ⟨(Finset.mem_inter.mp hi).2,he⟩⟩

theorem Schedule.optimize [Nonempty I] (a : Schedule G R X r L m h) (b : I → ℕ) :
    ∃ f, ∀ x ∈ X, Best G R X r L b f x := by
  suffices ∀ S ⊆ X, (∀ x ∈ S, before G X r x ⊆ S) →
      ∃ f, ∀ x ∈ S, Best G R X r L b f x from
    this X (Finset.Subset.refl _) (fun _ _ => Finset.filter_subset _ _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs hd
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨fun _ => Classical.arbitrary I,by simp⟩
    obtain ⟨x,hx,hr⟩ := S.exists_max_image r hn
    have he (y) (hy : y ∈ S) : before G X r y ⊆ S.erase x := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun e =>
        (hr y hy).not_gt (e ▸ (Finset.mem_filter.mp hz).2.2),hd _ hy hz⟩
    obtain ⟨f,hf⟩ := ih _ (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans hs)
      (fun y hy => he _ (Finset.mem_of_mem_erase hy))
    have ho : (options G R X r L f x).Nonempty := by
      obtain ⟨i,_,hi⟩ := a.available f x (T := Finset.univ) (by simpa using a.room x (hs hx))
      exact ⟨i,hi⟩
    obtain ⟨i,hi,hb⟩ := Finset.exists_max_image _ (score b x) ho
    let g := Function.update f x i
    have hg (y) (hy : y ∈ S.erase x) : g y = f y :=
      Function.update_of_ne (Finset.mem_erase.mp hy).1 _ _
    refine ⟨g,fun y hy => ?_⟩
    rw [Best,options_congr (fun z hz => hg z (he y hy hz))]
    by_cases e : y = x
    · rw [e,show g x = i by simp [g]]
      exact ⟨hi,hb⟩
    have hy' := Finset.mem_erase.mpr ⟨e,hy⟩
    rw [hg _ hy']
    exact hf y hy'

end Papers.Shared.Balance
