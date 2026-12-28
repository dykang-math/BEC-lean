module

public import Papers.Paper01.Arrays.InitialGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

def crossing (e : P × X) : X ⊕ P → P × X :=
  Sum.elim (fun x => (e.1,x)) (fun p => (p,e.2))

theorem crossing_unique (he : e ∈ entries L) (hn : e ∉ line L l)
    (hi : i ∈ line L l) (hx : i ∈ axes L e) : i = crossing e l := by
  obtain ⟨_,hl⟩ := mem_axes.mp hx
  cases l with
  | inl x =>
    have h := ((mem_row L i x).mp hi).2
    refine Prod.ext ?_ h
    exact hl.resolve_right fun heq => hn ((mem_row L e x).mpr ⟨he,heq.symm.trans h⟩)
  | inr p =>
    have h := ((mem_col L i p).mp hi).2
    refine Prod.ext h ?_
    exact hl.resolve_left fun heq => hn ((mem_col L e p).mpr ⟨he,heq.symm.trans h⟩)

theorem scale_mass {a c : ℝ} (hq : 0 < q) (ha : a ≤ c*q^100) :
    2 * (q^3)⁻¹ * a ≤ 2*c*q^97 := by
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(q^3)⁻¹)).trans_eq
  rw [show q^100 = q^3*q^97 from pow_add q 3 97]
  calc
    _ = (2*c)*((q^3)⁻¹*q^3)*q^97 := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hq.ne'),mul_one]

theorem absorb_loss (hq : 0 < q) (hu : q ≤ 1/2) :
    12 * q^97 ≤ q^90 ∧ q^90 ≤ q := by
  have h₁ := hu.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  refine ⟨?_,pow_le_of_le_one hq.le h₁ (by decide)⟩
  rw [show q^97 = q^7*q^90 from pow_add q 7 90,← mul_assoc]
  apply mul_le_of_le_one_left (pow_nonneg hq.le _)
  have ht := pow_le_pow_left₀ hq.le hu 7
  linarith only [ht]

theorem Maintained.test_line (h : Maintained A T q w) (hq : 0 < q)
    (hs : SmallTest L q S) (l : X ⊕ P) : ∑ i ∈ S ∩ line L l, w i ≤ 2*q^97 := by
  apply (h.scaled _).trans
  simpa only [mul_one] using scale_mass (c := 1) hq (by simpa using hs.2.2 l :
    entryMass L (S ∩ line L l) ≤ 1*q^100)

variable [Fintype X]

theorem A1.off_line (h₁ : A1 L T d o s q) (h₄ : A4 A q) (hq : 0 < q)
    (hu : q ≤ 1) (he : e ∈ entries L) (hn : e ∉ line L l) :
    entryMass L (line L l ∩ A.net.near e) ≤ 2*q^100 := by
  let f := fun i : P × X => entryWeight L i.1
  have ht : line L l ∩ A.net.near e ⊆ {crossing e l} ∪ (A.I e ∩ line L l) := by
    rw [near_entry A he]
    intro i hi
    obtain ⟨hi,ha⟩ := Finset.mem_inter.mp hi
    rcases Finset.mem_union.mp ha with hx|hx
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (crossing_unique he hn hi hx))
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hi⟩)
  apply (mass_mono L ht).trans
  apply (union_cost _ _ (w := f) (fun i => (entryWeight_pos L i.1).le)).trans
  rw [Finset.sum_singleton,two_mul]
  exact add_le_add (h₁.weight_le hq _) ((h₄.smallTest hu he).2.2 l)

theorem Maintained.off_line (h : Maintained A T q w) (h₁ : A1 L T d o s q)
    (h₄ : A4 A q) (hq : 0 < q) (hu : q ≤ 1)
    (he : e ∈ entries L) (hn : e ∉ line L l) :
    ∑ i ∈ line L l ∩ A.net.near e, w i ≤ 4*q^97 := by
  apply (h.scaled _).trans
  exact (scale_mass hq (h₁.off_line h₄ hq hu he hn)).trans_eq (by norm_num)

end Papers.Paper01.Arrays
