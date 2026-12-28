module

public import Papers.Paper01.CliqueExample
public import Papers.Paper01.BlockPairStatistic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Conclusions

open scoped Classical
open Papers.Shared

open CliqueExample Blocks

variable {m cols z : ℕ} {η : ℝ}

/-- Each neighborhood is a clique, including the empty neighborhood of an isolate. -/
theorem clique_neighborhood (x : Points m cols z) :
    t (family m cols z) x = (family m cols z).degree x * ((family m cols z).degree x - 1) := by
  let G := family m cols z
  have he : edgePairs G (G.neighborFinset x) (G.neighborFinset x) =
      (G.neighborFinset x).offDiag := by
    ext ⟨y,w⟩
    rw [mem_edgePairs,Finset.mem_offDiag]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2,h.2.ne⟩
    rintro ⟨hy,hw,hne⟩
    refine ⟨⟨hy,hw⟩,?_⟩
    rw [SimpleGraph.mem_neighborFinset] at hy hw
    change y ≠ w at hne
    change G.Adj y w
    cases x <;> cases y <;> cases w <;> simp only [G,family] at hy hw ⊢
    exact ⟨hy.1.symm.trans hw.1,fun h => hne (congrArg Sum.inl h)⟩
  rw [← neighborhood_pairs,he,Finset.offDiag_card,G.card_neighborFinset_eq_degree,
    Nat.mul_sub,Nat.mul_one]

/-- A clique vertex enters the low set exactly at the reciprocal boundary. -/
theorem clique_low_iff (hm : 1 ≤ m) (i : Fin cols) (j : Fin (m+1)) (z : ℕ) (η : ℝ) :
    Sum.inl (i,j) ∈ lowVertices (family m cols z) η ↔ η ≤ 1/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [mem_lowVertices,clique_neighborhood,degree_clique,maxDegree_family _ _ (Nat.pos_of_ne_zero
    (by have := i.isLt; omega)),Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,le_div_iff₀ hp,
    sq,← mul_assoc]
  rw [mul_comm (m:ℝ) ((m:ℝ)-1),mul_le_mul_iff_left₀ hp]
  constructor <;> intro h <;> linarith only [h]

theorem isolate_low (hm : 1 ≤ m) (hu : η ≤ 1) (i : Fin (m-1)) :
    Sum.inr i ∈ lowVertices (graph m m) η := by
  rw [mem_lowVertices,clique_neighborhood,degree_isolated,zero_mul,Nat.cast_zero,maxDegree _ hm]
  exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)

/-- Both graphs are copies of the same example. The two low sets are full
and satisfy the size bound in S2 despite strict slack in the degree product. -/
theorem reciprocal_failure (hm : 1 ≤ m) (hη : 0 < η) (hu : η ≤ 1/(m:ℝ)) :
    let G := graph m m
    let n := Fintype.card (Vertex m m)
    d G G = m ∧ b G G = m ∧ d G G * b G G < n ∧ ¬ Packs G G ∧
      lowVertices G η = Finset.univ ∧ η*n ≤ ((lowVertices G η).card:ℝ) ∧ 0 < η*n := by
  have he : η ≤ 1 := hu.trans (div_le_self zero_le_one (Nat.one_le_cast.mpr hm))
  have hl : lowVertices (graph m m) η = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro (⟨i,j⟩|i)
    · exact (clique_low_iff hm i j _ _).mpr hu
    exact isolate_low hm he i
  simp only [d,b,maxDegree m hm,min_self,max_self]
  have hk : m*m < Fintype.card (Vertex m m) := by rw [card_vertex hm]; omega
  refine ⟨trivial,trivial,hk,not_packs hm le_rfl,hl,?_,
    mul_pos hη (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hk))⟩
  rw [hl,Finset.card_univ]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) he

theorem clique_low_isolates (hm : 1 ≤ m) (hη : 1/(m:ℝ) < η) (hu : η ≤ 1) :
    lowVertices (graph m m) η =
      (Finset.univ : Finset (Fin (m-1))).image Sum.inr := by
  ext x
  rcases x with ⟨i,j⟩|i
  · rw [clique_low_iff hm]
    rw [iff_false_intro hη.not_ge]
    simp
  simp [isolate_low hm hu i]

/-- Explicit constants for the order n/m of the two low sets in Section 11.2. -/
theorem clique_low_size (hm : 2 ≤ m) (hη : 1/(m:ℝ) < η) (hu : η ≤ 1) :
    let n := Fintype.card (Vertex m m)
    let a := (lowVertices (graph m m) η).card
    a = m-1 ∧ n ≤ 4*m*a ∧ m*a ≤ n := by
  have hp : 1 ≤ m := by omega
  have he : (lowVertices (graph m m) η).card = m-1 := by
    rw [clique_low_isolates hp hη hu,Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ,Fintype.card_fin]
  refine ⟨he,?_⟩
  rw [he,card_vertex hp,Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one,mul_assoc 4 m m]
  have h₂ := Nat.mul_le_mul_left m hm
  simp only [Nat.mul_succ,Nat.mul_zero] at h₂
  omega

/-- The actual stability parameter lies strictly above the reciprocal boundary. -/
theorem clique_stability_level (hm : 2 ≤ m) :
    (lowVertices (graph m m) (delta m)).card = m-1 := by
  apply (clique_low_size hm _ (delta_le_one (by omega))).1
  rw [one_div,← Real.rpow_neg_one,delta]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < m by omega))
    (by norm_num)

end Papers.Paper01.Conclusions
