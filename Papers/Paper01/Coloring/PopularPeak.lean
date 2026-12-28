module

public import Papers.Paper01.Coloring.PopularBuckets
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

theorem peak_upper : peak L n ≤ topSize n := Finset.sup_le fun i _ => size_le_top n i

theorem peak_interval {i : I} (hi : i ∈ popular L n) :
    n i ≤ peak L n ∧ peak L n ≤ n i+1 :=
  ⟨Finset.le_sup hi,peak_upper.trans (mem_popular.mp hi).1⟩

theorem SmallClasses.peak_data (h : SmallClasses s L β Γ n T) (hs : Ready s L β) :
    1 ≤ peak L n ∧ topSize n ≤ peak L n+1 ∧
    bucket n (peak L n) ⊆ popular L n ∧
    Fintype.card I/L^7 ≤ ((bucket n (peak L n)).card:ℝ) := by
  obtain ⟨i,hi,he⟩ := (popular L n).exists_mem_eq_sup (h.popular_nonempty hs) n
  have ht := mem_popular.mp hi
  change peak L n = n i at he
  rw [he]
  exact ⟨by have := h.two; omega,ht.1,bucket_inside hi,ht.2⟩

/-- If both sizes occur in the movable part, only the D2 exceptions are fixed. -/
theorem SmallClasses.both_sizes (h : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (hb : (bucket n (peak L n)).card < (popular L n).card) :
    (((popular L n)ᶜ).card:ℝ) ≤ β*Fintype.card I := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  have hp := (h.peak_data hs).2.2.1
  have hl := (mem_popular.mp hi).1
  have hu := peak_upper (L := L) (n := n)
  have hc := (peak_interval hi).1
  have hn' := mt mem_bucket.mpr hn
  have ht := bucket_inside hi
  rw [show n i = topSize n-1 by omega] at ht
  rw [show peak L n = topSize n by omega] at hp
  have hh := h.few.other (L := L) (c := 0) (by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr ht,Finset.sdiff_eq_empty_iff_subset.mpr hp]
    simp)
  exact hh.trans_eq (add_zero _)

theorem SmallClasses.majority (h : SmallClasses s L β Γ n T) (hs : Ready s L β) :
    (Fintype.card I:ℝ) ≤ 3/2 * (popular L n).card := by
  have hx := h.popular_many hs
  have hh := (hs.share (Nat.cast_nonneg (Fintype.card I))).2
  have he := congrArg (Nat.cast (R := ℝ)) (Finset.card_add_card_compl (popular L n))
  rw [Nat.cast_add] at he
  linarith only [hx,hh,he,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end Papers.Paper01.Coloring
