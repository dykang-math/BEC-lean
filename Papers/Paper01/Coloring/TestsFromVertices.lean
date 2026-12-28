module

public import Papers.Paper01.Coloring.FixedRectangles
public import Papers.Paper01.GraphLemmaStatements
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {m : ℝ}

variable {a b : ℝ}

def benches (n : I → ℕ) := Finset.univ.image (bench n)

theorem bench_mem (i : I) : bench n i ∈ benches n := Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem bench_fit (h : (topSize n:ℝ) ≤ b) (Z) (hz : Z ∈ benches n) :
    (Z.card:ℝ) ≤ 2*b := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  rw [bench_card]
  linarith only [h,(Nat.cast_le (α := ℝ)).mpr (size_le_top n i),
    Nat.cast_nonneg (α := ℝ) (n i)]

omit [Fintype I] in
theorem bench_once {W : Type*} {X : I → Finset W} {c : W → I} {Y : Finset (Finset W)}
    (ho : ∀ Z ∈ Y, ∃ i, X i = Z) (hc : ∀ x i, x ∈ X i ↔ c x = i)
    (x : W) : (Y.filter fun Z => x ∈ Z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have he (Z) (hz : Z ∈ Y.filter fun Z => x ∈ Z) : Z = X (c x) := by
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,rfl⟩ := ho Z ht
    rw [(hc x i).mp hx]
  exact fun Z hz Z' hz' => (he Z hz).trans (he Z' hz').symm

theorem bench_source (Z) (hz : Z ∈ benches n) : ∃ i, bench n i = Z := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨i,rfl⟩


variable {W : Type*} {Y : Finset (Finset W)}

def fromVertices (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset (Finset W))
    (T : Finset (Finset V)) :=
  rectangles T Y ∪ reversedNeighborhoodTests G Y

theorem forward_count (x : V) :
    testOccurrences (fromVertices G Y T) x ≤
      ((T.filter fun A => x ∈ A).card + G.degree x) * Y.card := by
  apply (testOccurrences_union_le (rectangles T Y) (reversedNeighborhoodTests G Y) x).trans
  apply (Nat.add_le_add (rectangles_count T Y x)
    (testOccurrences_reversedNeighborhoodTests_le G Y x)).trans
  rw [Nat.add_mul]

theorem forward_tests (hs : 16 ≤ s) (hk : (Y.card:ℝ) ≤ 2*s)
    (ho : ∀ x, ((T.filter fun Z => x ∈ Z).card:ℝ) ≤ 4*s)
    (hg : (G.maxDegree:ℝ) ≤ a) (hu : a ≤ 3*s)
    (ht : ∀ S ∈ T, (S.card:ℝ) ≤ 2*a) (hb : ∀ Z ∈ Y, (Z.card:ℝ) ≤ 2*b) :
    GraphZ3 4 s a b (fromVertices G Y T) := by
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact fit_rectangles ht hb p h
    obtain ⟨⟨x,Z⟩,hz,rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_,hb _ (Finset.mem_product.mp hz).2⟩
    change ((G.neighborFinset x).card:ℝ) ≤ _
    rw [G.card_neighborFinset_eq_degree]
    linarith only [hg,(Nat.cast_le (α := ℝ)).mpr (G.degree_le_maxDegree x),
      Nat.cast_nonneg (α := ℝ) (G.degree x)]
  intro x
  apply ((Nat.cast_le (α := ℝ)).mpr (forward_count (Y := Y) x)).trans
  rw [Nat.cast_mul,Nat.cast_add]
  have hp : 1 ≤ s := by linarith
  have hc : ((T.filter fun A => x ∈ A).card:ℝ)+G.degree x ≤ 7*s := by
    linarith only [ho x,hg,hu,(Nat.cast_le (α := ℝ)).mpr (G.degree_le_maxDegree x)]
  have he := mul_le_mul hc hk (Nat.cast_nonneg _) (show 0 ≤ 7*s by linarith)
  linarith only [he,mul_le_mul_of_nonneg_right hs (sq_nonneg s),
    pow_le_pow_right₀ hp (by decide : 3 ≤ 4),sq_nonneg s]

end Papers.Paper01.Coloring
