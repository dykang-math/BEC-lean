module

public import Papers.Paper01.Arrays.ThinLines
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

def rest (A : Problem L) (l : X ⊕ P) (i : P × X) := A.net.near i \ line L l

omit [Fintype X] in
theorem line_removed (A : Problem L) (hi : i ∈ line L l) :
    A.net.near i \ rest A l i = line L l := by
  ext k
  rw [rest,Finset.mem_sdiff,Finset.mem_sdiff]
  exact ⟨fun hh => Classical.byContradiction fun hn => hh.2 ⟨hh.1,hn⟩,
    fun hh => ⟨line_near A hi hh,fun hn => hn.2 hh⟩⟩

omit [Fintype X] in
theorem removed_axes (A : Problem L) (hi : i ∈ entries L) :
    A.net.near i \ axes L i = A.I i := by
  ext k
  rw [near_entry A hi,Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun hh => hh.1.resolve_left hh.2, fun hh =>
    ⟨Or.inr hh,fun hn => Finset.disjoint_left.mp (axes_disjoint A i) hn hh⟩⟩

include h h₁ h₄ hq hu

theorem Maintained.trim_line (l : X ⊕ P) :
    Trim A.net w (line L l) (rest A l) q := by
  refine ⟨fun _ _ => Finset.sdiff_subset,?_,?_⟩
  · intro i hi
    rw [line_removed A hi]
    exact h.lines l
  intro i hi
  rw [line_removed A hi,interaction_flip]
  have hv := line_valid L l hi
  have ht := (h.sub (show rest A l i ⊆ A.net.near i from Finset.sdiff_subset)).trans
    ((h.load hq.le).total i)
  have hc (k : P × X) (hk : k ∈ rest A l i) :
      ∑ j ∈ line L l ∩ A.net.near k, w j ≤ 4*q^97 := by
    obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp hk
    exact h.off_line h₁ h₄ hq (hu.trans (by norm_num)) (near_valid hv hn) hm
  calc
    _ ≤ (∑ k ∈ rest A l i, w k) * (4*q^97) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hc k hk) (h.nonneg k)
    _ ≤ 3 * (4*q^97) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ q := by linarith only [(absorb_loss hq hu).1,(absorb_loss hq hu).2]

theorem Maintained.rest_incident (l : X ⊕ P) (k : P × X) :
    2 * (∑ i ∈ incident (line L l) (rest A l) k, w i) ≤ q^90 := by
  by_cases hn : (incident (line L l) (rest A l) k).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨he,hk⟩ := Finset.mem_sdiff.mp he
    have hs : incident (line L l) (rest A l) k ⊆ line L l ∩ A.net.near k := by
      intro j hj
      obtain ⟨hj,ha⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_inter.mpr ⟨hj,A.net.symm (Finset.mem_sdiff.mp ha).1⟩
    have hb := (h.sub hs).trans (h.off_line h₁ h₄ hq (hu.trans (by norm_num))
      (near_valid (line_valid L l hi) he) hk)
    linarith only [hb, (absorb_loss hq hu).1, pow_nonneg hq.le 97]
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,mul_zero]
  exact pow_nonneg hq.le _

end Papers.Paper01.Arrays
