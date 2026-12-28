module

public import Papers.Paper01.Many.JointTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

variable {U : W → Finset (Finset W)}
open Coloring


variable {i j : ↥f.Z} {S : Finset (Point X v)} {x : Point X v} {p : GraphTest (Point X v) g.Node}
variable {l : ↥g.Z} {Z : Finset g.Node}

theorem occ_union {Y Z : Type*} [DecidableEq (GraphTest Y Z)]
    (P Q : Finset (GraphTest Y Z)) (x : Y) :
    testOccurrences (P ∪ Q) x ≤ testOccurrences P x + testOccurrences Q x := by
  unfold testOccurrences
  rw [Finset.filter_union]
  exact Finset.card_union_le ..

theorem direct_power (hk : 64 ≤ k) :
    (3*k^2)*(6*k^2)+6*k^3+108*k^6 ≤ k^12 := by
  have hh : 1 ≤ k := by omega
  have he : 132 * k^6 ≤ k^12 := by
    rw [show 12 = 6+6 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 132 ≤ 64^6) (Nat.pow_le_pow_left hk _))
  linarith only [he,pow_le_pow_right₀ hh (by decide : 4 ≤ 6),
    pow_le_pow_right₀ hh (by decide : 3 ≤ 6)]

theorem back_power (hk : 64 ≤ k) :
    (2*k+k)*(8*k^2)+2*k^2 ≤ k^12 := by
  have hh : 1 ≤ k := by omega
  have he : 26 * k^3 ≤ k^12 := by
    rw [show 12 = 9+3 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 26 ≤ 64^9) (Nat.pow_le_pow_left hk _))
  linarith only [he,pow_le_pow_right₀ hh (by decide : 2 ≤ 3)]

theorem Grid.direct_count (m : Grid k n ε β α ξ f g T b X O v)
    (hu : Ordered g U) (x : Point X v) :
    testOccurrences (direct f g T U X v b) x ≤ D G ^ 12 := by
  have h₁ : testOccurrences (rectangles (allSources f T X v) (g.tests U)) x ≤
      (3*D G^2)*(6*D G^2) := by
    apply (rectangles_count _ _ _).trans
    apply Nat.mul_le_mul _ (m.scene.test_count hu)
    apply le_trans _ (m.source_occ x)
    apply le_of_eq
    congr 3
  rw [direct]
  apply (occ_union _ _ x).trans
  apply (Nat.add_le_add ((occ_union _ _ x).trans
    (Nat.add_le_add h₁ (m.forward_local hu x))) (m.dynamic_count x)).trans
  exact direct_power (m.scene.range.count.trans m.scene.wide)

theorem Grid.back_count (m : Grid k n ε β α ξ f g T b X O v)
    (hu : Ordered g U) (y : g.Node) :
    testOccurrences (backwards f g T U X v b) y ≤ D F ^ 12 := by
  rw [backwards]
  apply (occ_union _ _ y).trans
  apply le_trans _ (back_power (m.scene.range.count.trans m.scene.wide'))
  apply Nat.add_le_add _ (m.reverse_local hu y)
  apply (forward_count (G := g.graph) (Y := allSources f T X v) (T := g.tests U) y).trans
  apply Nat.mul_le_mul _ m.all_count
  have hg : g.graph.degree y ≤ D F :=
    (g.graph.degree_le_maxDegree _).trans (Nat.cast_le.mp m.scene.right_max)
  apply Nat.add_le_add _ hg
  apply le_trans _ (hu.test_frequency m.scene.right.toCandidates m.scene.range.scale_right y)
  apply le_of_eq
  congr 3

theorem Grid.direct_z3 (m : Grid k n ε β α ξ f g T b X O v)
    (hu : Ordered g U) (hk : k = D G) :
    GraphZ3 12 k (jointCap ξ g) (width F) (direct f g T U X v b) := by
  refine ⟨m.direct_size hu,fun x => ?_⟩
  rw [hk,← Nat.cast_pow]
  exact Nat.cast_le.mpr (m.direct_count hu x)

theorem Grid.back_z3 (m : Grid k n ε β α ξ f g T b X O v)
    (hu : Ordered g U) (hk : k = D F) :
    GraphZ3 12 k (width F) (jointCap ξ g) (backwards f g T U X v b) := by
  refine ⟨m.back_size hu,fun y => ?_⟩
  rw [hk,← Nat.cast_pow]
  exact Nat.cast_le.mpr (m.back_count hu y)

end Papers.Paper01.Many
