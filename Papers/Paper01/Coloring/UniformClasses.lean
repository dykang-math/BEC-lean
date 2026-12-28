module

public import Papers.Paper01.Coloring.TinyClasses
public import Papers.Shared.Combinatorics.LayerMatch
import Mathlib.Tactic.NormNum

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

/-- Equal independent sets, inside an arbitrary pool. -/
structure Groups (P : SimpleGraph H) (W : Finset H) (ℓ : ℕ) (Y : J → Finset H) : Prop where
  size : ∀ j, (Y j).card = ℓ
  mem : ∀ j, Y j ⊆ W
  unique : ∀ ⦃x i j⦄, x ∈ Y i → x ∈ Y j → i = j
  free : ∀ i, ∀ x ∈ Y i, ∀ y ∈ Y i, ¬ P.Adj x y

def largeAt (s : ℝ) (w : Watch H V) (X : Finset H) (v : V) :=
  level s < ((X ∩ w.nbr v).card:ℝ)

structure Checked (s K : ℝ) (w : Watch H V) (X : Finset H) : Prop where
  tests : ∀ Z ∈ w.tests, ((X ∩ Z).card:ℝ) ≤ level s
  few : ((Finset.univ.filter (largeAt s w X)).card:ℝ) ≤ (s^8)⁻¹*K

/-- The two budgets are for the reserve draws and the ordinary draws. -/
structure EqualParts (s K : ℝ) (P : SimpleGraph H) (W : Finset H)
    (w : Watch H V) (ℓ : ℕ) (Y : J → Finset H) : Prop extends Groups P W ℓ Y where
  checked : ∀ j, Checked s K w (Y j)
  bound : ∀ x, ((Finset.univ.filter fun j => largeAt s w (Y j) x).card:ℝ) ≤
    2*((s^8)⁻¹*K)

def Filled (s K : ℝ) (P : SimpleGraph H) (W : Finset H) (w : Watch H V) (ℓ k : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (Y : J → Finset H),
    Fintype.card J = k ∧ EqualParts s K P W w ℓ Y

omit [Fintype H] [DecidableRel P.Adj] in
theorem Groups.cover (h : Groups P W ℓ Y') (hc : W.card = ℓ*Fintype.card J) (x)
    (hx : x ∈ W) : ∃ i, x ∈ Y' i := by
  have h₁ : Finset.univ.biUnion Y' ⊆ W := by
    intro y hy
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hy
    exact h.mem i hi
  have h₂ := Finset.card_biUnion (s := Finset.univ) (t := Y')
    (fun i _ j _ hn => Finset.disjoint_left.mpr (fun _ hi hj => hn (h.unique hi hj)))
  simp only [h.size,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] at h₂
  rw [← Finset.eq_of_subset_of_card_le h₁ (by rw [hc,h₂])] at hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i,hi⟩

omit [Fintype H] [DecidableRel P.Adj] in
theorem Groups.short (h : Groups P W ℓ Y') (hl : (ℓ:ℝ) ≤ level s) (hk : 0 ≤ K) :
    EqualParts s K P W w ℓ Y' := by
  have he (j) (Z : Finset H) : ((Y' j ∩ Z).card:ℝ) ≤ level s :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
      (by rw [h.size]; exact hl)
  have ht (j x) : ¬ largeAt s w (Y' j) x := not_lt_of_ge (he j _)
  have hh : 0 ≤ (s^8)⁻¹*K := mul_nonneg (inv_nonneg.mpr (Even.pow_nonneg (by decide) _)) hk
  refine ⟨h,fun j => ⟨fun _ _ => he _ _,?_⟩,fun x => ?_⟩
  · simpa only [ht,Finset.filter_false,Finset.card_empty,Nat.cast_zero] using hh
  simpa only [ht,Finset.filter_false,Finset.card_empty,Nat.cast_zero] using
    mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hh

end Papers.Paper01.Coloring
