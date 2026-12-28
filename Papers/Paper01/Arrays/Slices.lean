module

public import Papers.Paper01.Arrays.TrimTests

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

variable {Y : Type*}

/-- Select all rows or all columns with a common indexing convention. -/
structure Slices (L : Layout P X J) (Y : Type*) where
  index : P × X → Y
  tag : Y → X ⊕ P
  member : ∀ i y, i ∈ line L (tag y) ↔ i ∈ entries L ∧ index i = y

def byRows (L : Layout P X J) : Slices L X :=
  ⟨Prod.snd,Sum.inl,mem_row L⟩

def byCols (L : Layout P X J) : Slices L P :=
  ⟨Prod.fst,Sum.inr,mem_col L⟩

def Slices.fiber (B : Slices L Y) (y : Y) := line L (B.tag y)

def Slices.coeff (B : Slices L Y) (S : Finset (P × X)) (y : Y) :=
  entryMass L (S ∩ B.fiber y)

theorem Slices.coeff_nonneg (B : Slices L Y) (S : Finset (P × X)) (y : Y) :
    0 ≤ B.coeff S y := mass_nonneg L _

variable [Fintype Y]

theorem Slices.coeff_sum (B : Slices L Y) (hs : S ⊆ entries L) :
    ∑ y, B.coeff S y = entryMass L S := by
  have he (y : Y) : S ∩ B.fiber y = S.filter fun i => B.index i = y := by
    ext i
    rw [Finset.mem_inter,Finset.mem_filter,Slices.fiber,B.member]
    exact and_congr_right fun hi => and_iff_right (hs hi)
  simp only [Slices.coeff,entryMass,he]
  exact Finset.sum_fiberwise S B.index (fun i => entryWeight L i.1)

theorem Slices.coeff_bound (B : Slices L Y) (hs : SmallTest L q S) (i : P × X) :
    incidence Finset.univ B.fiber (B.coeff S) i ≤ q^100 := by
  have hsub : incident Finset.univ B.fiber i ⊆ {B.index i} := by
    intro y hy
    exact Finset.mem_singleton.mpr ((B.member i y).mp (Finset.mem_filter.mp hy).2).2.symm
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := B.coeff S) hsub
    (fun y _ _ => B.coeff_nonneg S y))
  rw [Finset.sum_singleton]
  exact hs.2.2 _

variable [Fintype X]

theorem Slices.budget (B : Slices L Y) (h : Maintained A T q w) (hq : 0 < q)
    (hu : q ≤ 1) (hs : SmallTest L q S) :
    Budget w Finset.univ B.fiber (B.coeff S) q 1 where
  nonneg y _ := B.coeff_nonneg S y
  mass := by rw [B.coeff_sum hs.1]; exact hs.2.1.trans (by norm_num)
  localWeight y _ := (h.lines (B.tag y)).trans (sub_le_self _ hq.le)
  small i := by
    rw [div_one]
    exact (B.coeff_bound hs i).trans (pow_le_pow_of_le_one hq.le hu (by decide))

theorem Slices.estimate (B : Slices L Y) (h : Maintained A T q w) (hq : 0 < q)
    (hu : q ≤ 1) (hs : SmallTest L q S) (p : Bias (P × X)) (u : P × X → ℝ) (r : ℕ) :
    Estimate A w p S q 1
      (fun x => projected Finset.univ B.fiber (B.coeff S) (after A.net u w p r x)) := by
  refine ⟨(B.budget h hq hu hs).project A.net p u r,scoped_projected ?_ _ _ _ _⟩
  intro y _ hy
  have he : (S ∩ B.fiber y).Nonempty := by
    by_contra he
    exact hy (by simp [Slices.coeff,Finset.not_nonempty_iff_eq_empty.mp he,entryMass])
  obtain ⟨i,hi⟩ := he
  obtain ⟨hm,hz⟩ := Finset.mem_inter.mp hi
  exact (line_near A hz).trans (near_zone hm A.net)

end Papers.Paper01.Arrays
