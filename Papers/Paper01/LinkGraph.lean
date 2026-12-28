module

public import Papers.Paper01.SparseBlockStatistics
public import Papers.Paper01.EmptyConstraints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared

variable {X V : Type*} {q s B B' N : ℝ} {d o : ℕ}

/-- Add the marked vertex exactly once. -/
def support (tst : GraphTest X V) : Finset X :=
  match tst.2 with
  | .inl _ => tst.1
  | .inr z => insert z tst.1

theorem mem_support (tst : GraphTest X V) (x : X) :
    x ∈ support tst ↔ x ∈ tst.1 ∨ tst.2 = Sum.inr x := by
  rcases tst with ⟨A,Z|z⟩ <;> simp [support, or_comm, eq_comm]

def incident (tests : Finset (GraphTest X V)) (x : X) :=
  tests.filter fun t => x ∈ t.1 ∨ t.2 = Sum.inr x

/-- Add the cliques that determine which blocks must be exposed. -/
def linkGraph (H : SimpleGraph X) (tests : Finset (GraphTest X V)) : SimpleGraph X :=
  H ⊔ SimpleGraph.fromRel (fun x y => ∃ t ∈ tests, x ∈ support t ∧ y ∈ support t)

theorem linkGraph_adj (H : SimpleGraph X) (tests : Finset (GraphTest X V)) (x y : X) :
    (linkGraph H tests).Adj x y ↔ H.Adj x y ∨
      (x ≠ y ∧ ∃ t ∈ tests, x ∈ support t ∧ y ∈ support t) := by
  rw [linkGraph, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro (h|⟨hne,h|h⟩)
    · exact .inl h
    · exact .inr ⟨hne,h⟩
    · obtain ⟨t,ht,hy,hx⟩ := h
      exact .inr ⟨hne,t,ht,hx,hy⟩
  · rintro (h|⟨hne,h⟩)
    · exact .inl h
    · exact .inr ⟨hne,.inl h⟩

theorem card_biUnion_real {I J : Type*} (A : Finset I) (f : I → Finset J) {b : ℝ}
    (hb : ∀ i ∈ A, ((f i).card : ℝ) ≤ b) :
    ((A.biUnion f).card : ℝ) ≤ A.card * b := by
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum hb).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

def leftLists (extra : ExtraEdges X V) : X → Finset X :=
  match extra with
  | .inl E => E
  | .inr _ => fun _ => ∅

def rightLists (extra : ExtraEdges X V) : V → Finset V :=
  match extra with
  | .inl _ => fun _ => ∅
  | .inr E => E

variable [Fintype X] [Fintype V] {G : SimpleGraph X} {F : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel F.Adj] {tests : Finset (GraphTest X V)}
  {extra : ExtraEdges X V}

theorem list_bounds (he : GraphZ4 q B B' extra) (hq : 0 < q) (hb : 0 ≤ B) (hb' : 0 ≤ B') :
    ExtraEdgeBounds q B (leftLists extra) ∧ ExtraEdgeBounds q B' (rightLists extra) := by
  cases extra with
  | inl E => exact ⟨he, extraEdgeBounds_empty hq.le hb'⟩
  | inr E => exact ⟨extraEdgeBounds_empty hq.le hb, he⟩

theorem augmented_degree {E : X → Finset X} (hg : (G.maxDegree : ℝ) ≤ B)
    (he : ExtraEdgeBounds q B E) (hq : 0 < q) (hu : q ≤ 1) (x : X) :
    ((partners (addListedEdges G E).Adj x).card : ℝ) ≤ 3 * B / q := by
  let I := Finset.univ.filter fun y => x ∈ E y
  have hh : partners (addListedEdges G E).Adj x ⊆ G.neighborFinset x ∪ E x ∪ I := by
    intro y hy
    rcases (addListedEdges_adj G E _ _).mp (Finset.mem_filter.mp hy).2 with h|⟨_,h|h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hc := (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hh' : ((G.neighborFinset x).card : ℝ) ≤ B := by
    rw [G.card_neighborFinset_eq_degree]
    exact (Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans hg
  have hb := (Nat.cast_nonneg _).trans hg
  have hqB : B ≤ B / q := (le_div_iff₀ hq).mpr (mul_le_of_le_one_right hb hu)
  have hx := (he.1 x).2.trans (mul_le_of_le_one_left hb (pow_le_one₀ hq.le hu))
  have hi : (I.card : ℝ) ≤ B / q := he.2 x
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  rw [mul_div_assoc]
  linarith

variable (K : SimpleGraph X)

/-- Include the vertex itself to account for the root block. -/
def close (x : X) : Finset X := insert x (partners K.Adj x)

theorem mem_close (x y : X) :
    y ∈ close K x ↔ y = x ∨ K.Adj x y := by
  simp [close, partners]

theorem closed_symm {x y : X} (h : y ∈ close K x) : x ∈ close K y := by
  rw [mem_close] at h ⊢
  exact h.imp Eq.symm SimpleGraph.Adj.symm

def linkBound (s q B : ℝ) (o : ℕ) : ℝ := 1 + 3 * B / q + s ^ o * (2 * B + 1)

omit [Fintype V] in
theorem link_degree {E : X → Finset X} (hg : (G.maxDegree : ℝ) ≤ B)
    (he : ExtraEdgeBounds q B E) (ht : GraphZ3 o s B B' tests)
    (hq : 0 < q) (hu : q ≤ 1) (x : X) :
    ((close (linkGraph (addListedEdges G E) tests) x).card : ℝ) ≤ linkBound s q B o := by
  let H := addListedEdges G E
  let U := (incident tests x).biUnion support
  have hs : close (linkGraph H tests) x ⊆ insert x (partners H.Adj x ∪ U) := by
    intro y hy
    rw [mem_close, linkGraph_adj] at hy
    rcases hy with rfl|h|⟨_,t,ht',hx,hy'⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨t,Finset.mem_filter.mpr ⟨ht',(mem_support _ _).mp hx⟩,hy'⟩))
  have hb : 0 ≤ B := (Nat.cast_nonneg _).trans hg
  have hu' : (U.card : ℝ) ≤ s ^ o * (2 * B + 1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (ht.2 x) (by positivity : 0 ≤ 2 * B + 1))
    apply card_biUnion_real (incident tests x) support
    intro t hm
    have hz := (ht.1 t (Finset.mem_filter.mp hm).1).1
    have hb' : (support t).card ≤ t.1.card + 1 := by
      rcases t with ⟨A,Z|z⟩
      · exact Nat.le_succ _
      · exact Finset.card_insert_le z A
    apply (Nat.cast_le.mpr hb').trans
    push_cast
    linarith
  have hc := (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  have hd : ((partners H.Adj x).card : ℝ) ≤ 3 * B / q := augmented_degree hg he hq hu x
  unfold linkBound
  linarith

theorem z1_range {n : ℕ} (hz : GraphZ1 d n s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) :
    0 < B ∧ 0 < B' ∧ B ≤ 2 * q ^ 1000 * n ∧ B' ≤ 2 * q ^ 1000 * n := by
  have hp := (scale_of_z1 hz hq hu).2
  have hh : q ^ (-(1000:ℝ)) = (q ^ 1000)⁻¹ := by simp
  have hi : (q ^ 1000)⁻¹ ≤ B := hh ▸ hz.2.2.1
  have hj : (q ^ 1000)⁻¹ ≤ B' := hh ▸ hz.2.2.2.1
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hi
  have hb' : 0 < B' := lt_of_lt_of_le (by positivity) hj
  refine ⟨hb, hb', ?_, ?_⟩
  · rw [mul_comm 2, mul_assoc, ← inv_mul_le_iff₀ (pow_pos hq 1000), mul_comm]
    exact (mul_le_mul_of_nonneg_left hj hb.le).trans hp
  · rw [mul_comm 2, mul_assoc, ← inv_mul_le_iff₀ (pow_pos hq 1000)]
    exact (mul_le_mul_of_nonneg_right hi hb'.le).trans hp

theorem augmented_sparse {E : X → Finset X} (h : Scale q N)
    (hg : (G.maxDegree : ℝ) ≤ B) (he : ExtraEdgeBounds q B E)
    (hb : B ≤ 2 * q ^ 1000 * N) (x : X) :
    ((partners (addListedEdges G E).Adj x).card : ℝ) ≤ 6 * q ^ 999 * N := by
  apply (augmented_degree hg he h.1 h.le_one x).trans
  rw [div_le_iff₀ h.1]
  apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  rw [pow_succ q 999]
  ring

end Papers.Paper01.Blocks
