module

public import Papers.Paper01.Many.ColumnSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Table Coloring Papers.Shared.Relabel

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


variable {T : V → Finset (Finset V)} {S : Finset f.Node} {A : Finset f.Node}

variable {I : Type*} [Fintype I] {t : I → ℕ} {l : ℕ}

def sampleTests (f : Frame G ε) (T : V → Finset (Finset V)) (S : Finset f.Node) :=
  (f.tests T).image (traceSet S)

theorem UnitSample.test (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (a : Accuracy k α ξ ζ) (ho : Ordered f T)
    (Y : Finset ↥S) (hy : Y ∈ sampleTests f T S) :
    (Y.card:ℝ) ≤ 2*quota ξ f g := by
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hy
  rw [trace_card]
  exact (u.upper h ho (Finset.mem_union_left _ ha)).trans
    (mul_le_mul_of_nonneg_right (by
      linarith only [h.tolerance_le a,
        pow_le_one₀ h.range.xi.le h.range.xi_one (n := 30)]) (Nat.cast_nonneg _))

theorem UnitSample.closed (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (a : Accuracy k α ξ ζ) (ho : Ordered f T) (x : ↥S) :
    ((restricted f.graph S).degree x:ℝ)+1 ≤ (1+2*ζ)*quota ξ f g := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,restricted_neighbors,trace_card]
  obtain ⟨_,_,_,_,hm⟩ := h.share_error a
  linarith only [u.upper h ho (watched_neighbor T x.val),hm]

theorem UnitSample.triangles (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (a : Accuracy k α ξ ζ) (x : ↥S) :
    (Papers.Paper01.t (restricted f.graph S) x:ℝ) ≤ (1-α^2/4)*(quota ξ f g:ℝ)^2 := by
  rw [← arcs_neighborhood,restricted_neighbors,restricted_arcs]
  apply (u.arcs_le h x.val).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [a.small,a.pos]) (sq_nonneg _)

theorem sample_frequency (ho : Ordered f T)
    (hf : Candidates f γ a) (sc : Scale ε γ) (x : ↥S) :
    ((sampleTests f T S).filter fun Z => x ∈ Z).card ≤ 2*D G := by
  exact (trace_freq (f.tests T) x).trans (ho.test_frequency hf sc x.val)

end Papers.Paper01.Many
