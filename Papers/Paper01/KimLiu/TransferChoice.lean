module

public import Papers.Paper01.KimLiu.Transfers

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
include P F

/-- With unit quotas the outgoing and incoming tokens can be paired arbitrarily. -/
theorem Profile.single_transfers (ht : t = 1) :
    ∃ (J : Type) (_inst : Fintype J) (src dst : J → Option I), Transfers c d t m a N f src dst := by
  let g (i : Option I) := extra t m (cell c i).card (N+f i)
  let b (i : Option I) := givenUp t m (cell c i).card (N+f i)
  have he (i) : (cell c i).card + b i = N + f i + g i := extra_balance _ _ _ _
  have hsum : ∑ i, g i = ∑ i, b i := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => he i
    simp only [Finset.sum_add_distrib,cell_sum,Finset.sum_const,smul_eq_mul,Finset.card_univ,
      Fintype.card_option] at hh
    have eq : Fintype.card I + 1 = d+1 := by have := P.total; omega
    rw [eq, F.order] at hh
    omega
  have lim : ∑ i, g i ≤ 8*((d+1)*a) := by
    have dd := P.transfer_cost F
    change (∑ i : I, g (some i)) + (∑ i : I, b (some i)) ≤ _ at dd
    rw [Fintype.sum_option,Fintype.sum_option (f := b)] at hsum
    rw [Fintype.sum_option]
    by_cases h : g none = 0
    · omega
    have hb : b none = 0 := by
      unfold b givenUp
      unfold g at h
      simp [extra,ht] at h ⊢
      omega
    omega
  let e := Fintype.equivOfCardEq ((tokens g).trans (hsum.trans (tokens b).symm))
  refine ⟨Σ i, Fin (g i),inferInstance,Sigma.fst,fun j => (e j).1,?_,?_,?_,?_,?_⟩
  · intro j hh
    have h₁ : 0 < g j.1 := Nat.zero_lt_of_lt j.2.isLt
    have h₂ : 0 < b (e j).1 := Nat.zero_lt_of_lt (e j).2.isLt
    change j.1 = (e j).1 at hh
    rw [hh] at h₁
    simp [b,g,givenUp,extra,ht] at h₁ h₂
    omega
  · intro i
    have hs := tokens_cell g (Equiv.refl _) (some i)
    change (cell Sigma.fst (some i)).card = g (some i) at hs
    rw [hs,tokens_cell b e (some i)]
    exact he _
  · intro i hi
    have hs := tokens_cell g (Equiv.refl _) i
    change (cell Sigma.fst i).card = g i at hs
    rw [hs]
    exact extra_bound (F.demand i hi)
  · exact (tokens g).le.trans lim
  · omega

omit F P [Fintype I] in
theorem split_card {K : Type} [Fintype K] (u : J → Option I) (v : K → Option I)
    (i : Option I) :
    (cell (Sum.elim u v) i).card = (cell u i).card + (cell v i).card := by
  simp only [cell_card,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  congr 2

omit F P in
theorem side_card (g : I → ℕ) (i : I) :
    (cell (fun j : Σ i, Fin (g i) => some j.1) (some i)).card = g i := by
  have hs := tokens_cell g (Equiv.refl _) i
  have hc : cell (fun j : Σ i, Fin (g i) => some j.1) (some i) =
      cell (fun j : Σ i, Fin (g i) => j.1) i := by ext; simp [mem_cell]
  exact (congrArg Finset.card hc).trans hs


/-- For larger last quotas every transfer has one endpoint at the last cell. -/
theorem Profile.transfers :
    ∃ (J : Type) (_inst : Fintype J) (src dst : J → Option I), Transfers c d t m a N f src dst := by
  by_cases ht : t = 1
  · exact P.single_transfers F ht
  let g (i : I) := extra t m (cell c (some i)).card (N+f (some i))
  let b (i : I) := givenUp t m (cell c (some i)).card (N+f (some i))
  let J := (Σ i, Fin (g i)) ⊕ (Σ i, Fin (b i))
  let u : J → Option I := Sum.elim (fun j => some j.1) (fun _ => none)
  let v : J → Option I := Sum.elim (fun _ => none) (fun j => some j.1)
  have hu (i) : (cell u (some i)).card = g i := by
    rw [split_card, side_card]
    simp [cell]
  have hv (i) : (cell v (some i)).card = b i := by
    rw [split_card, side_card]
    simp [cell]
  refine ⟨J,inferInstance,u,v,?_,?_,?_,?_,?_⟩
  · rintro (j|j) <;> simp [u,v]
  · intro i
    rw [hu,hv]
    exact extra_balance _ _ _ _
  · rintro (_|i) hi
    · exact (ht hi).elim
    rw [hu]
    exact extra_bound (F.demand _ hi)
  · dsimp only [J]
    rw [Fintype.card_sum,tokens,tokens]
    exact P.transfer_cost F
  · intro h i hi
    have hpos : 0 < g i := by simp [g,extra,h,hi]
    exact ⟨Sum.inl ⟨i,⟨0,hpos⟩⟩,rfl,rfl⟩

end Papers.Paper01.KimLiu
