module

public import Papers.Paper01.Coloring.UniformClasses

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


/-- The still uncolored classes can be labeled in any order within each layer. -/
def Completion (s K : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : I → ℕ) (T : Finset (Finset V)) (F : Finset I) (X : Finset V) :=
  ∃ D, Batch s K G n T F D ∧ (∀ i ∈ F, D i ⊆ X) ∧
    ∀ v, (countAt s G F D v:ℝ) ≤ 2*((s^8)⁻¹*K)

omit [Fintype I] in
theorem count_map {D : J → Finset V} {a : ↥F ↪ J}
    (ha : ∀ i : ↥F, C i.val = D (a i)) (v : V) :
    countAt s G F C v ≤ (heavyAt s G D v).card := by
  let S := F.filter fun i => excess s G (C i) v
  let b : ↥S → J := fun j => a ⟨j.val,(Finset.mem_filter.mp j.property).1⟩
  have hi : Function.Injective b :=
    fun _ _ h => Subtype.ext (congrArg (fun i : ↥F => i.val) (a.injective h))
  have hs : Finset.univ.image b ⊆ heavyAt s G D v := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold b
    rw [← ha]
    exact (Finset.mem_filter.mp j.property).2
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hh
  exact hh

omit [Fintype I] in
theorem allocate {D : J → Finset V} (hc : F.card = Fintype.card J)
    (h₁ : ∀ i ∈ F, n i ≤ ℓ ∧ ℓ ≤ n i+1)
    (h₂ : ∀ j, (D j).card ≤ ℓ ∧ ℓ ≤ (D j).card+1)
    (he : ∑ i ∈ F, n i = ∑ j, (D j).card)
    (hu : ∀ ⦃x i j⦄, x ∈ D i → x ∈ D j → i = j)
    (hx : ∀ j, D j ⊆ X) (hg : ∀ j, GoodClass s K G T (D j))
    (hb : ∀ v, ((heavyAt s G D v).card:ℝ) ≤ 2*((s^8)⁻¹*K)) :
    Completion s K G n T F X := by
  obtain ⟨a,ha⟩ := match_layers (m := fun j => (D j).card) h₁ h₂ hc he
  let C := fun i => if hi : i ∈ F then D (a ⟨i,hi⟩) else ∅
  have hh (i) (hi : i ∈ F) : C i = D (a ⟨i,hi⟩) := by simp [C,hi]
  refine ⟨C,⟨?_,?_,?_⟩,?_,fun v => (Nat.cast_le.mpr
    (count_map (a := a) (C := C) (D := D) (fun i => hh i i.property) v)).trans (hb v)⟩
  · intro i hi
    rw [hh i hi]
    exact (ha ⟨i,hi⟩).symm
  · intro x i j hi hj hxi hxj
    rw [hh i hi] at hxi
    rw [hh j hj] at hxj
    exact congrArg (fun i : ↥F => i.val) (a.injective (hu hxi hxj))
  · intro i hi
    rw [hh i hi]
    exact hg _
  intro i hi
  rw [hh i hi]
  exact hx _

theorem Problem.complete (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (hr : Rare s G Γ n T B (popular L n)ᶜ C)
    (hu : ∀ x, (countAt s G (popular L n)ᶜ C x:ℝ) ≤ (s^8)⁻¹*Fintype.card I)
    (hd : Completion s (Fintype.card I) G n T (popular L n) (vacant (popular L n)ᶜ C)) :
    Solvable s G Γ n T B := by
  obtain ⟨D,hD,hv,hb⟩ := hd
  exact h.join hc hs hr hu hD hv hb

end Papers.Paper01.Coloring
