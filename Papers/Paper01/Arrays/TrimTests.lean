module

public import Papers.Paper01.Arrays.TrimLines
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}
  {p : Bias (P × X)} {u : P × X → ℝ} {r : ℕ}

attribute [local instance] entryOrder

variable [Fintype X]
  (h : Maintained A T q w) (h₁ : A1 L T d o s q) (h₄ : A4 A q) (hq : 0 < q) (hu : q ≤ 1/2)

include h h₁ h₄ hq hu in
theorem Maintained.trim_test (hs : SmallTest L q S) :
    Trim A.net w S (Arrays.axes L) q := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [near_entry A (hs.1 hi)]
    exact Finset.subset_union_left
  · intro i hi
    rw [removed_axes A (hs.1 hi)]
    exact h.incompat i (hs.1 hi)
  intro i hi
  have hv := hs.1 hi
  rw [removed_axes A hv]
  have hc (k : P × X) (hk : k ∈ A.I i) :
      ∑ j ∈ Arrays.axes L i ∩ A.net.near k, w j ≤ 8*q^97 := by
    have hn := fun ha => Finset.disjoint_left.mp (axes_disjoint A i) ha hk
    have hcol : k ∉ line L (.inr i.1) := fun he => hn (Finset.mem_union_left _ he)
    have hrow : k ∉ line L (.inl i.2) := fun he => hn (Finset.mem_union_right _ he)
    have hb := h.off_line h₁ h₄ hq (hu.trans (by norm_num)) (A.valid i hk) hcol
    have hd := h.off_line h₁ h₄ hq (hu.trans (by norm_num)) (A.valid i hk) hrow
    rw [Arrays.axes,Finset.union_inter_distrib_right]
    apply (union_cost _ _ h.nonneg).trans
    exact (add_le_add hb hd).trans (by linarith)
  calc
    _ ≤ (∑ k ∈ A.I i, w k) * (8*q^97) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hc k hk) (h.nonneg k)
    _ ≤ 1 * (8*q^97) := mul_le_mul_of_nonneg_right
      ((h.incompat i hv).trans (sub_le_self _ hq.le)) (by positivity)
    _ ≤ q := by linarith only [(absorb_loss hq hu).1,(absorb_loss hq hu).2,pow_nonneg hq.le 97]

include h hq hu in
theorem Maintained.axes_incident (hs : SmallTest L q S) (k : P × X) :
    2 * (∑ i ∈ incident S (Arrays.axes L) k, w i) ≤ q^90 := by
  have ht : incident S (Arrays.axes L) k ⊆ (S ∩ col L k.1) ∪ (S ∩ row L k.2) := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    rcases (mem_axes.mp he).2 with hc|hr
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨hi,(mem_col L i _).mpr ⟨hs.1 hi,hc.symm⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨hi,(mem_row L i _).mpr ⟨hs.1 hi,hr.symm⟩⟩)
  have ha := ((h.sub ht).trans (union_cost _ _ h.nonneg)).trans
    (add_le_add (h.test_line hq hs (.inr k.1)) (h.test_line hq hs (.inl k.2)))
  linarith only [ha,(absorb_loss hq hu).1,pow_nonneg hq.le 97]

structure Estimate (A : Problem L) (w : P × X → ℝ) (p : Bias (P × X)) (S : Finset (P × X))
    (q b : ℝ) (Φ : ((P × X) → Bool) → ℝ) : Prop where
  control : Controlled A.net w p q b Φ
  scope : Scoped A.net S Φ

include h h₁ h₄ hq hu

theorem Maintained.line_estimate (hr : Round A.net w p) (l : X ⊕ P) :
    Estimate A w p (line L l) q 1 (proxy A.net w p (line L l) (rest A l)) := by
  have ht := h.trim_line h₁ h₄ hq hu l
  exact ⟨ht.controlled hr ((h.lines l).trans (by linarith only [hq]))
    (h.rest_incident h₁ h₄ hq hu l),ht.scoped p⟩

theorem Maintained.test_estimate (hr : Round A.net w p) (h₂ : A2 L T q) (hs : S ∈ T) :
    Estimate A w p S q 1 (proxy A.net w p S (Arrays.axes L)) := by
  have ht := h.trim_test h₁ h₄ hq hu (h₂ S hs)
  exact ⟨ht.controlled hr (h.tests S hs) (h.axes_incident hq hu (h₂ S hs)),ht.scoped p⟩

end Papers.Paper01.Arrays
