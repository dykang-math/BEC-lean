module

public import Papers.Paper01.Coloring.PairBounds
import Mathlib.Tactic.Linarith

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


open Papers.Shared.DenseMatching

open Papers.Shared

omit [Fintype V] [DecidableRel G.Adj] in
theorem no_split_padded {d a : ℕ} {U Z : Finset (V ⊕ Fin a)}
    (h : DenseMatching.Split (padded G a) (augmented X a) U Z d)
    (hx : X.Nonempty) (ha : 0 < a) : False := by
  obtain ⟨x,hx⟩ := hx
  let y : Fin a := ⟨0,ha⟩
  have h₁ : Sum.inl x ∈ augmented X a := Finset.inl_mem_disjSum.mpr hx
  rw [h.sides] at h₁
  have h₃ (U Z) (h : DenseMatching.Split (padded G a) (augmented X a) U Z d)
      (hx : Sum.inl x ∈ U) : False := by
    have hy : Sum.inr y ∈ U := by
      have hh : Sum.inr y ∈ augmented X a := Finset.inr_mem_disjSum.mpr (Finset.mem_univ y)
      rw [h.sides] at hh
      exact hh.resolve_right fun h' => by
        have := h.cross _ hx _ h'
        simp [padded] at this
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Z.card from
      (Nat.succ_pos d).trans_le h.sizeB)
    cases z with
    | inl _ => have := h.cross _ hy _ hz; simp [padded] at this
    | inr _ => have := h.cross _ hx _ hz; simp [padded] at this
  exact h₁.elim (h₃ _ _ h) (h₃ _ _ h.symm)

omit [DecidableRel Γ.Adj] in
theorem Pool.with_dummy (p : Pool s γ L β R G Γ n T B C)
    (he : peak L n = 2) (hd : 0 < extras L n) :
    Filled s (Fintype.card I) (padded G (extras L n))
      (augmented (vacant (popular L n)ᶜ C) (extras L n))
      (watch G .inl T ∅) (peak L n) (popular L n).card := by
  have hh := p.ground.pool
  rw [he] at hh ⊢
  rcases p.ground.toAfterClique.pairing p.ground.toSizeData hh with hp|⟨A,D,d,h,_⟩
  · refine fill_pairs hh hp ?_ (Nat.cast_nonneg _)
    unfold level
    nlinarith [p.scale.log]
  exfalso
  refine no_split_padded h (Finset.card_pos.mp ?_) hd
  rw [augmented_card] at hh
  have : extras L n ≤ (popular L n).card := Nat.sub_le ..
  omega

theorem Problem.from_pairs (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Ready s L β) (he : peak L n = 2)
    (hd : extras L n = 0) (hr : Rare s G Γ n T B (popular L n)ᶜ C)
    (hp : Paired G (vacant (popular L n)ᶜ C)) : Solvable s G Γ n T B := by
  have ht : ∀ i ∈ (popular L n)ᶜ, (n i:ℝ) ≤ level s := by
    intro i _
    have hh : n i ≤ 3 := by
      have := size_le_top n i
      have := (hc.peak_data hs).2.1
      omega
    exact (Nat.cast_le.mpr hh).trans (by norm_num; linarith [hs.level])
  apply h.complete hc hs hr
  · intro v
    rw [short_count hr.toBatch ht,Nat.cast_zero]
    exact mul_nonneg (inv_nonneg.mpr (Even.pow_nonneg (by decide) _)) (Nat.cast_nonneg _)
  let W := vacant (popular L n)ᶜ C
  have hExt : Extension G W G W (Function.Embedding.refl V) :=
    ⟨fun _ => Iff.rfl,fun _ _ h => h,fun x _ hn => (hn ⟨x,rfl⟩).elim⟩
  have hw := Rare.augment_card hc hs hr
  rw [augmented_card,hd,add_zero,he] at hw
  exact hExt.restore (fun i hi => he ▸ peak_interval hi)
    (hr.toBatch.vacant_card hc.total) hw
    (fill_pairs hw hp (by linarith [hs.level]) (Nat.cast_nonneg _))

/-- All that can remain in the pair case is one nonempty odd rare class
and a complete join on the unpadded pool. -/
theorem Pool.pair_obstruction (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (p : Pool s γ L β R G Γ n T B C) (he : peak L n = 2) :
    Solvable s G Γ n T B ∨
      (extras L n = 0 ∧ (vacant (popular L n)ᶜ C).card = 2*(popular L n).card ∧
      (∃ A D d, DenseMatching.Split G (vacant (popular L n)ᶜ C) A D d ∧
        31*(popular L n).card ≤ 32*d) ∧
      ∃ i ∈ (popular L n)ᶜ, (C i).card = 1 ∨ (C i).card = 3) := by
  by_cases hd : 0 < extras L n
  · exact Or.inl (p.solve h hc hs (p.with_dummy he hd))
  have hz := Nat.eq_zero_of_not_pos hd
  have hw := Rare.augment_card hc hs p.rare
  rw [augmented_card,hz,add_zero,he] at hw
  rcases (h.inflated_graph p.scale).pairing p.scale.toSizeData hw with hp|⟨A,D,d,hcut,hd'⟩
  · exact Or.inl (h.from_pairs hc hs he hz p.rare hp)
  refine Or.inr ⟨hz,hw,⟨A,D,d,hcut,hd'⟩,?_⟩
  have hb := (hc.peak_data hs).2.2.1
  have hub : bucket n (peak L n) = popular L n :=
    Finset.eq_of_subset_of_card_le hb (Nat.sub_eq_zero_iff_le.mp hz)
  by_contra! hf
  have hr (i) (hi : i ∈ (popular L n)ᶜ) : n i = 0 := by
    have hn : n i ≠ 2 := fun h => Finset.mem_compl.mp hi
      (hb (mem_bucket.mpr (h.trans he.symm)))
    have hh := hf i hi
    rw [p.rare.card i hi] at hh
    have ht := (hc.peak_data hs).2.1
    have ht' := size_le_top n i
    omega
  have hu : vacant (popular L n)ᶜ C = Finset.univ := by
    have hm := p.rare.toBatch.volume
    rw [Finset.sum_eq_zero hr] at hm
    rw [vacant,Finset.card_eq_zero.mp hm,Finset.compl_empty]
  rw [hu] at hw hcut
  apply hcut.not_even
  apply h.parity
  · rw [Finset.card_univ] at hw
    have := p.scale.toSizeData.scale_pairs.1
    omega
  intro i hi
  have hmem : i ∈ popular L n := by
    by_contra hn
    exact hi.ne' (hr i (Finset.mem_compl.mpr hn))
  rw [← hub] at hmem
  exact (mem_bucket.mp hmem).trans he

end Papers.Paper01.Coloring
