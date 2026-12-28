module

public import Papers.Paper01.Coloring.RareColors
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


variable {D : I → Finset V}

theorem Batch.vacant_card (h : Batch s K G n T Fᶜ C) (ht : ∑ i, n i = Fintype.card V) :
    (vacant Fᶜ C).card = ∑ i ∈ F, n i := by
  have hh := Finset.card_add_card_compl (Fᶜ.biUnion C)
  rw [h.volume,← ht,← Finset.sum_add_sum_compl F] at hh
  unfold vacant
  omega

theorem Batch.partition (h : Batch s K G n T Finset.univ C) (ht : ∑ i, n i = Fintype.card V) :
    Partition s G n T C := by
  have he := Finset.eq_univ_of_card _ (h.volume.trans ht)
  exact ⟨⟨fun i => h.card i (Finset.mem_univ _),fun x => by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp
      (show x ∈ Finset.univ.biUnion C by rw [he]; exact Finset.mem_univ _)
    exact ⟨i,hi⟩,fun _ _ _ => h.unique (Finset.mem_univ _) (Finset.mem_univ _)⟩,
    fun i => (h.good i (Finset.mem_univ _)).free,fun i => (h.good i (Finset.mem_univ _)).tests⟩

def combine (F : Finset I) (C D : I → Finset V) (i : I) := if i ∈ F then D i else C i

theorem Batch.combine (h : Batch s K G n T Fᶜ C) (hd : Batch s K G n T F D)
    (hs : ∀ i ∈ F, D i ⊆ vacant Fᶜ C) :
    Batch s K G n T Finset.univ (Coloring.combine F C D) := by
  have hn {x i j} (hi : i ∈ F) (hj : j ∉ F) (hx : x ∈ D i) (hy : x ∈ C j) : False :=
    Finset.mem_compl.mp (hs i hi hx) (Finset.mem_biUnion.mpr ⟨j,Finset.mem_compl.mpr hj,hy⟩)
  refine ⟨fun i _ => ?_,?_,fun i _ => ?_⟩
  · by_cases hi : i ∈ F
    · simpa [Coloring.combine,hi] using hd.card i hi
    simpa [Coloring.combine,hi] using h.card i (Finset.mem_compl.mpr hi)
  · intro x i j _ _ hx hy
    by_cases hi : i ∈ F <;> by_cases hj : j ∈ F <;>
      simp only [Coloring.combine,hi,hj,↓reduceIte] at hx hy
    · exact hd.unique hi hj hx hy
    · exact (hn hi hj hx hy).elim
    · exact (hn hj hi hy hx).elim
    exact h.unique (Finset.mem_compl.mpr hi) (Finset.mem_compl.mpr hj) hx hy
  by_cases hi : i ∈ F
  · simpa [Coloring.combine,hi] using hd.good i hi
  simpa [Coloring.combine,hi] using h.good i (Finset.mem_compl.mpr hi)

theorem combine_count (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset I) (C D : I → Finset V) (x : V) :
    (heavyAt s G (combine F C D) x).card ≤
      countAt s G Fᶜ C x + countAt s G F D x := by
  apply le_trans _ (Finset.card_union_le ..)
  apply Finset.card_le_card
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  by_cases hh : i ∈ F
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh,by simpa [combine,hh] using he⟩)
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hh,
    by simpa [combine,hh] using he⟩)

theorem Problem.join (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (hr : Rare s G Γ n T B (popular L n)ᶜ C)
    (hu : ∀ x, (countAt s G (popular L n)ᶜ C x:ℝ) ≤ (s^8)⁻¹*Fintype.card I)
    (hd : Batch s (Fintype.card I) G n T (popular L n) D)
    (hv : ∀ i ∈ popular L n, D i ⊆ vacant (popular L n)ᶜ C)
    (hb : ∀ x, (countAt s G (popular L n) D x:ℝ) ≤ 2*((s^8)⁻¹*Fintype.card I)) :
    Solvable s G Γ n T B := by
  have hp := hr.toBatch.combine hd hv
  apply h.of_counts hc hs (hp.partition h.total) (fun i => (hp.good i (Finset.mem_univ _)).few)
  · intro x
    apply (Nat.cast_le.mpr (combine_count s G (popular L n) C D x)).trans
    rw [Nat.cast_add]
    linarith only [hu x,hb x]
  · intro i hi
    simpa only [Permitted,combine,hi,↓reduceIte] using hr.allowed i (Finset.mem_compl.mpr hi)
  intro i hi j hj he
  have h₁ := Finset.mem_compl.mpr hi
  have h₂ := Finset.mem_compl.mpr hj
  simp only [combine,hi,hj,↓reduceIte]
  exact ⟨hr.neighbors i h₁ j h₂ he,hr.neighbors j h₂ i h₁ he.symm⟩

end Papers.Paper01.Coloring
