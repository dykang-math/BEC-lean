module

public import Papers.Paper01.Coloring.ConflictCounts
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

omit [Fintype V] in
/-- Adding one last vertex and deleting arbitrary auxiliary vertices preserves
the full test bound from a half-threshold estimate. -/
theorem one_extra {X Y Z : Finset V} (hl : 2 ≤ level s) (hx : (X \ Y).card ≤ 1)
    (hy : ((Y ∩ Z).card:ℝ) ≤ level s/2) :
    ((X ∩ Z).card:ℝ) ≤ level s := by
  have ht : X ∩ Z ⊆ (X \ Y) ∪ (Y ∩ Z) := by
    intro x hh
    obtain ⟨hx,hz⟩ := Finset.mem_inter.mp hh
    by_cases hm : x ∈ Y
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hm,hz⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hm⟩)
  have hb := union_size (show ((X \ Y).card:ℝ) ≤ 1 by exact_mod_cast hx) hy
  exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card ht)).trans (hb.trans (by linarith))

theorem Problem.of_counts (h : Problem s γ β G Γ n T B) (hc : SmallClasses s L β Γ n T)
    (hs : Ready s L β) (hp : Partition s G n T C)
    (ha : ∀ i, ((overfull s G (C i)).card:ℝ) ≤ (s^8)⁻¹*Fintype.card I)
    (hb : ∀ x, ((heavyAt s G C x).card:ℝ) ≤ 3*((s^8)⁻¹*Fintype.card I))
    (h₁ : ∀ i ∉ popular L n, Permitted B C i i)
    (h₂ : ∀ i ∉ popular L n, ∀ j ∉ popular L n, Γ.Adj i j → Compatible s G (C i) (C j)) :
    Solvable s G Γ n T B :=
  h.finish hc hs (C := C) ⟨hp,sparse_of_counts hc hs hp.toSplit ha hb,h₁,h₂⟩

theorem Problem.erase (h : Problem s γ β G Γ n T B) :
    Problem s γ β G Γ n (T.erase ∅) B := by
  refine { h with tests := fun Z hz => h.tests Z (Finset.mem_of_mem_erase hz),divided := ?_ }
  rcases h.divided with ⟨hk,ho⟩|⟨hm,hg,ht⟩
  · exact Or.inl ⟨hk,fun x => le_trans (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset ∅ T)))) (ho x)⟩
  exact Or.inr ⟨hm,hg,((Nat.cast_le (α := ℝ)).mpr
    (Finset.card_le_card (Finset.erase_subset ∅ T))).trans ht⟩

omit [DecidableRel Γ.Adj] [Fintype I] in
theorem Solvable.restore (h : Solvable s G Γ n (T.erase ∅) B) :
    Solvable s G Γ n T B := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,⟨⟨hc.toSplit,hc.free,?_⟩,hc.permitted,hc.nearby⟩⟩
  intro i Z hz
  by_cases he : Z = ∅
  · simp only [he,Finset.inter_empty,Finset.card_empty,Nat.cast_zero,level]
    exact sq_nonneg _
  exact hc.tests i Z (Finset.mem_erase.mpr ⟨he,hz⟩)

theorem Problem.reduce (h : Problem s γ β G Γ n T B) (hs : Ready s L β)
    (big : L*Fintype.card I < (Fintype.card V:ℝ) → Solvable s G Γ n T B)
    (small : SmallClasses s L β Γ n (T.erase ∅) → Solvable s G Γ n (T.erase ∅) B) :
    Solvable s G Γ n T B := by
  rcases lt_or_ge (L*Fintype.card I) (Fintype.card V:ℝ) with hm|hm
  · exact big hm
  by_cases hn : topSize n ≤ 1
  · exact h.single hn (by linarith [hs.level]) hs.betaPos.le (by linarith [hs.beta_small])
  exact (small (h.erase.small hs (Finset.notMem_erase _ _) (by omega) hm)).restore

end Papers.Paper01.Coloring
