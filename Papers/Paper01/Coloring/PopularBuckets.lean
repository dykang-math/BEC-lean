module

public import Papers.Paper01.Coloring.SingleColors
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

def peak (L : ℝ) (n : I → ℕ) := (popular L n).sup n

theorem skipped {a : ℕ} (hl : 0 < L) (h : topSize n ≤ a+1) :
    (((bucket n a \ popular L n).card):ℝ) ≤ Fintype.card I/L^7 := by
  rcases (bucket n a \ popular L n).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
  obtain ⟨hn,ht⟩ := Finset.mem_sdiff.mp hi
  have hc := mem_bucket.mp hn
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
  by_contra! hb
  exact ht (mem_popular.mpr (by rw [hc]; exact ⟨h,hb.le⟩))

theorem bucket_inside {i : I} (hi : i ∈ popular L n) : bucket n (n i) ⊆ popular L n := by
  intro j hj
  apply mem_popular.mpr
  rw [mem_bucket.mp hj]
  exact mem_popular.mp hi

theorem FewSmall.other {c : ℝ} (hf : FewSmall β n)
    (ha : (((bucket n (topSize n) \ popular L n).card):ℝ) +
      ((bucket n (topSize n-1) \ popular L n).card:ℝ) ≤ c) :
    (((popular L n)ᶜ).card:ℝ) ≤ β*Fintype.card I+c := by
  let X := Finset.univ.filter fun i => n i+1 < topSize n
  have hx : (popular L n)ᶜ ⊆ X ∪ ((bucket n (topSize n) \ popular L n) ∪
      (bucket n (topSize n-1) \ popular L n)) := by
    intro i hi
    have := size_le_top n i
    by_cases ht : n i+1 < topSize n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
    refine Finset.mem_union_right _ (Finset.mem_union.mpr ?_)
    by_cases he : n i = topSize n
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨mem_bucket.mpr he,Finset.mem_compl.mp hi⟩)
    exact Or.inr (Finset.mem_sdiff.mpr ⟨mem_bucket.mpr (by omega),Finset.mem_compl.mp hi⟩)
  have hb := union_size (show (X.card:ℝ) ≤ β*Fintype.card I from hf)
    (((Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le _ _)).trans
      ((Nat.cast_add ..).trans_le ha))
  exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hx)).trans hb

theorem Ready.share (h : Ready s L β) {K : ℝ} (hk : 0 ≤ K) :
    β*K ≤ K/L^7 ∧ K/L^7 ≤ K/128 := by
  have hl : 128 ≤ L^7 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.largeL 7
    norm_num at this
    exact this
  refine ⟨(le_div_iff₀ (by linarith)).mpr ?_,div_le_div_of_nonneg_left hk (by norm_num) hl⟩
  linarith only [mul_le_mul_of_nonneg_right h.rare hk,hk]

theorem SmallClasses.popular_nonempty (h : SmallClasses s L β Γ n T) (hs : Ready s L β) :
    (popular L n).Nonempty := by
  have hl := h.few.other (add_le_add
    (skipped (L := L) (n := n) hs.pos (Nat.le_succ _))
    (skipped (L := L) (n := n) hs.pos (show topSize n ≤ topSize n-1+1 by omega)))
  have hk : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr h.colors
  obtain ⟨ha,hb⟩ := hs.share hk.le
  by_contra ht
  rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.compl_empty,Finset.card_univ] at hl
  linarith

theorem SmallClasses.popular_many (h : SmallClasses s L β Γ n T) (hs : Ready s L β) :
    (((popular L n)ᶜ).card:ℝ) ≤ 2*(Fintype.card I/L^7) := by
  obtain ⟨i,hi⟩ := h.popular_nonempty hs
  have ht := Finset.sdiff_eq_empty_iff_subset.mpr (bucket_inside hi)
  have ha := (mem_popular.mp hi).1
  have hb := size_le_top n i
  have he := (hs.share (Nat.cast_nonneg (Fintype.card I))).1
  apply le_trans (b := β*Fintype.card I+Fintype.card I/L^7) _ (by linarith)
  apply h.few.other
  by_cases hx : n i = topSize n
  · rw [hx] at ht
    rw [ht,Finset.card_empty,Nat.cast_zero,zero_add]
    exact skipped hs.pos (by omega)
  rw [show n i = topSize n-1 by omega] at ht
  rw [ht,Finset.card_empty,Nat.cast_zero,add_zero]
  exact skipped hs.pos (by omega)

end Papers.Paper01.Coloring
