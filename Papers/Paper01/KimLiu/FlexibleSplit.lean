module

public import Papers.Paper01.KimLiu.FlexibleQuotas

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

def Primary {V I : Type} (H : SimpleGraph V) (l : V → Option I) : Prop :=
  ∀ x y, H.Adj x y → ∀ i, l x = some i → l y ≠ some i

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I] {H : SimpleGraph V}
  {G : SimpleGraph W} {d t n N : ℕ} {c : W → Option I}

theorem assign_primary [DecidableRel H.Adj]
    (ht : 1 ≤ t) (hc : Fintype.card I + t = d+1)
    (hv : Fintype.card V + (d+1)*N = Fintype.card W) (hd : ∀ x, H.degree x ≤ d)
    (c : W → Option I) :
    ∃ l : V → Option I, Meets c t ((Fintype.card W+1)/(d+1)) N l ∧ Primary H l ∧
      (t = 1 → ∀ x y, H.Adj x y → l x ≠ l y) := by
  obtain ⟨f,he⟩ := Equitable.equitablyColorable_of_forall_degree_lt (G := H)
    (Nat.succ_pos d) (fun x => Nat.lt_succ_of_le (hd x))
  have hex : ∀ i j, (cell f i).card ≤ (cell f j).card + 1 := by
    intro i j
    have h (a) : cell f a = Equitable.fiber f a := by
      ext v
      exact mem_cell.trans (Equitable.mem_fiber f a v).symm
    rw [h,h]
    exact he i j
  obtain ⟨e,hq⟩ := choose_assignment ht hc hv c f hex
  let g (i : Fin (d+1)) : Option I :=
    if h : ∃ j, e j = i then h.choose else none
  have hg (i) : g (e i) = i := by
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    unfold g
    rw [dite_eq_left h]
    exact e.injective h.choose_spec
  have gs (i j) (h : g i = some j) : e (some j) = i := by
    unfold g at h
    split at h
    · rename_i hx
      exact h ▸ hx.choose_spec
    · contradiction
  refine ⟨fun x => g (f x),fun i hi => le_trans (hq i hi) (Nat.add_le_add_left ?_ _),
    fun x y hxy i h1 h2 => f.valid hxy ((gs _ _ h1).symm.trans (gs _ _ h2)),?_⟩
  · exact Finset.card_le_card fun x hx => mem_cell.mpr
      ((congrArg g (mem_cell.mp hx)).trans (hg _))
  · intro ht' x y hxy h
    have hb := (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective,by rw [Fintype.card_option,Fintype.card_fin]; omega⟩
    obtain ⟨i,hi⟩ := hb.2 (f x)
    obtain ⟨j,hj⟩ := hb.2 (f y)
    change g (f x) = g (f y) at h
    rw [← hi,← hj,hg,hg] at h
    exact f.valid hxy (hi.symm.trans ((congrArg e h).trans hj))

theorem maximize_primary {l : V → Option I} {m : ℕ}
    (ht : t ≠ 1) (hq : Meets c t m N l) (hp : Primary H l) :
    ∃ g : V → Option I, Meets c t m N g ∧ Primary H g ∧
      ∀ x, g x = none → ∀ i, ∃ y, H.Adj x y ∧ g y = some i := by
  let L := Finset.univ.filter fun g : V → Option I => Meets c t m N g ∧ Primary H g
  obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image L (fun g => (cell g none).card)
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq,hp⟩⟩
  obtain ⟨hq',hp'⟩ := (Finset.mem_filter.mp hg).2
  refine ⟨g,hq',hp',?_⟩
  intro x hx i
  by_contra hno
  let k (y : V) := if y = x then some i else g y
  have hk : k ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro j hj
      cases j with
      | none => exact (ht hj).elim
      | some b =>
        apply (hq' _ hj).trans
        apply Nat.add_le_add_left
        refine Finset.card_le_card fun y hy => mem_cell.mpr ?_
        have h := mem_cell.mp hy
        have hne : y ≠ x := fun he => by subst y; simp [hx] at h
        simpa [k,hne] using h
    · intro u v he j hu hv
      by_cases hux : u = x
      · subst u
        simp [k] at hu
        simp [k,he.ne.symm] at hv
        exact hno ⟨v,he,hu.symm ▸ hv⟩
      by_cases hvx : v = x
      · subst v
        simp [k] at hv
        simp [k,hux] at hu
        exact hno ⟨u,he.symm,hv.symm ▸ hu⟩
      exact hp' _ _ he j (by simpa [k,hux] using hu) (by simpa [k,hvx] using hv)
  apply (not_lt_of_ge (hmin k hk)) (Finset.card_lt_card ?_)
  refine ⟨fun y hy => ?_,fun h => ?_⟩
  · have hh := mem_cell.mp hy
    by_cases he : y = x
    · simp [k,he] at hh
    exact mem_cell.mpr (by simpa [k,he] using hh)
  · have := mem_cell.mp (h (mem_cell.mpr hx))
    simp [k] at this

theorem split_flexible [DecidableRel H.Adj]
    (ht : 1 ≤ t) (hc : Fintype.card I + t = d+1)
    (hv : Fintype.card V + (d+1)*N = Fintype.card W) (hd : ∀ x, H.degree x ≤ d)
    (c : W → Option I) :
    ∃ l : V → Option I, Meets c t ((Fintype.card W+1)/(d+1)) N l ∧ Primary H l ∧
      ∀ x, l x = none → ((H.neighborFinset x).filter fun y => l y = none).card < t := by
  obtain ⟨l,hq,hp,h⟩ := assign_primary ht hc hv hd c
  by_cases h₁ : t = 1
  · refine ⟨l,hq,hp,fun x hx => ?_⟩
    have he : ((H.neighborFinset x).filter fun y => l y = none) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hy
      exact h h₁ x y ((H.mem_neighborFinset _ _).mp ha) (hx.trans hb.symm)
    rw [he,Finset.card_empty]
    exact ht
  obtain ⟨g,htg,hpg,hg⟩ := maximize_primary h₁ hq hp
  refine ⟨g,htg,hpg,fun x hx => ?_⟩
  choose f hf hf' using hg x hx
  have hi : Function.Injective f := fun i j hij => Option.some.inj
    ((hf' i).symm.trans ((congrArg g hij).trans (hf' j)))
  have hl : (Finset.univ : Finset I).card ≤
      ((H.neighborFinset x).filter fun y => ¬ g y = none).card := by
    apply Finset.card_le_card_of_injOn f _ hi.injOn
    exact fun i _ => Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr (hf i),
      by simp [hf']⟩
  rw [Finset.card_univ] at hl
  have he := Finset.card_filter_add_card_filter_not (s := H.neighborFinset x)
    (fun y => g y = none)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at he
  have := hd x
  omega

end Papers.Paper01.KimLiu
