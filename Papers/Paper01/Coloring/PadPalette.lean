module

public import Papers.Paper01.Coloring.ProjectClasses
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Sum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}

  {e : V ↪ H}

omit [Fintype H] [DecidableRel P.Adj] [Fintype I] in
theorem Extension.restore (he : Extension G X P W e)
    (hn : ∀ i ∈ F, n i ≤ ℓ ∧ ℓ ≤ n i+1) (hu : X.card = ∑ i ∈ F, n i)
    (hc : W.card = ℓ*F.card) (hp : Filled s K P W (watch G e T ∅) ℓ F.card) :
    Completion s K G n T F X := by
  obtain ⟨J,_,D,hj,hd⟩ := hp
  refine allocate (D := fun j => original e (D j)) hj.symm hn ?_ ?_ ?_ ?_ (he.checked hd) ?_
  · intro j
    rw [← hd.size j]
    exact he.layers (hd.mem j) (hd.free j)
  · exact hu.symm.trans (he.project hd.toGroups (by rw [hj,hc])).symm
  · exact fun _ _ _ h₁ h₂ => hd.unique (mem_original.mp h₁) (mem_original.mp h₂)
  · exact fun j _ hx => (he.mem _).mp (hd.mem j (mem_original.mp hx))
  intro v
  apply le_trans _ (hd.bound v)
  exact Nat.cast_le.mpr (Finset.card_le_card (fun j hj' => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp hj').2
      (Nat.cast_le.mpr (original_inter ..))⟩))

def padded (G : SimpleGraph V) (d : ℕ) := G ⊕g (⊤ : SimpleGraph (Fin d))

def augmented (X : Finset V) (d : ℕ) := X.disjSum (Finset.univ : Finset (Fin d))

def extras (L : ℝ) (n : I → ℕ) :=
  (popular L n).card - (bucket n (peak L n)).card

omit [Fintype V] in
theorem padded_extension (G : SimpleGraph V) (X : Finset V) (d : ℕ) :
    Extension G X (padded G d) (augmented X d) .inl := by
  refine ⟨fun v => Finset.inl_mem_disjSum,fun _ _ h => h,?_⟩
  rintro (x|x) _ h (y|y) _ h' hn
  · exact (h ⟨_,rfl⟩).elim
  · exact (h ⟨_,rfl⟩).elim
  · exact (h' ⟨_,rfl⟩).elim
  exact fun hxy : x = y => hn (congrArg Sum.inr hxy)

omit [Fintype V] in
theorem augmented_card (X : Finset V) (d : ℕ) : (augmented X d).card = X.card+d := by
  rw [augmented,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]

theorem SmallClasses.extra_count (hc : SmallClasses s L β Γ n T) (hs : Ready s L β) :
    (∑ i ∈ popular L n, n i) + extras L n = peak L n * (popular L n).card := by
  have h := short_mass (fun i hi => peak_interval (i := i) (L := L) (n := n) hi)
  have he : (popular L n).filter (fun i => n i = peak L n) = bucket n (peak L n) := by
    ext i
    rw [Finset.mem_filter,← mem_bucket]
    exact and_iff_right_of_imp (fun hi => (hc.peak_data hs).2.2.1 hi)
  have hh := Finset.card_filter_add_card_filter_not (s := popular L n) (fun i => n i = peak L n)
  rw [he] at hh
  unfold extras
  rw [← h]
  simp only [ne_eq]
  omega

theorem Rare.augment_card (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (hr : Rare s G Γ n T B (popular L n)ᶜ C) :
    (augmented (vacant (popular L n)ᶜ C) (extras L n)).card = peak L n * (popular L n).card := by
  rw [augmented_card,hr.toBatch.vacant_card hc.total,hc.extra_count hs]

end Papers.Paper01.Coloring
