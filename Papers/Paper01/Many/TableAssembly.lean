module

public import Papers.Paper01.Many.RowConflicts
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

variable {e : Point X v ≃ g.Node} {Y : Finset W} {φ : ↥X ≃ ↥Y}

open Papers.Shared.PermutationStats

variable {A : Finset V} {B : Finset W}

open Filter

theorem six_room :
    ∀ᶠ k : ℕ in atTop, 6*structuralEpsilon k * level k ≤ Real.sqrt (structuralEpsilon k) := by
  filter_upwards [small_log (i := 1) le_rfl,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3)]
    with k hk hl
  let L := Real.log (k:ℝ)
  change 3 ≤ L at hl
  have hp : 0 < L := by linarith
  have he := structuralEpsilon_pos k
  rw [decay_one,← one_div,le_div_iff₀ (pow_pos hp 8)] at hk
  have h₁ : 36*L^4 ≤ L^8 := by
    rw [show 8 = 4+4 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num : (36:ℝ) ≤ 3^4)
      (pow_le_pow_left₀ (by norm_num) hl 4)) (pow_pos hp _).le
  change 6 * structuralEpsilon k * L^2 ≤ _
  apply (Real.le_sqrt (by positivity) he.le).mpr
  have hh := (mul_le_mul_of_nonneg_left h₁ he.le).trans hk
  linarith only [mul_le_mul_of_nonneg_right hh he.le]

theorem Grid.batches (m : Grid k n ε β α ξ f g T b X O v) (l : ↥g.Z) :
    ((f.lift (b l)).card:ℝ) ≤ ε^30*width F := by
  apply (m.lift_size l).trans
  apply mul_le_mul_of_nonneg_right _ (width_pos F).le
  linarith only [m.scene.range.alpha_xi,m.scene.range.xi_beta,m.scene.range.fast,
    m.scene.range.beta,pow_le_pow_of_le_one m.scene.range.pos.le
      m.scene.range.one (by decide : 30 ≤ 100)]

theorem Transport.fixed (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (hs : 6*ε*level k ≤ Real.sqrt ε) :
    FixedBounds G F ε (chart f b X) (chart g (rowClass e) Y) (blocked G F φ) := by
  have hp (a : ℕ) (ha : a ≠ 0) : ε^a ≤ Real.sqrt ε :=
    (pow_le_of_le_one hr.pos.le hr.one ha).trans hr.le_sqrt
  refine ⟨fun i => ⟨?_,?_⟩,fun l => ⟨?_,?_⟩,h.batches,h.mass hr,?_⟩
  · exact fun r hx => (h.forward_row i r hx).trans
      (mul_le_mul_of_nonneg_right hs (width_pos G).le)
  · exact fun y hy => (h.reverse_row hr i y hy).trans
      (mul_le_mul_of_nonneg_right (hp 13 (by decide)) (width_pos G).le)
  · exact fun x hx => (h.column_cost hr l x hx).trans
      (mul_le_mul_of_nonneg_right (hp 13 (by decide)) (width_pos F).le)
  · exact fun y _ => (hits_card _ _ _).trans ((h.batches l).trans
      (mul_le_mul_of_nonneg_right (hp 30 (by decide)) (width_pos F).le))
  intro y hy
  have hh := (h.good_degree hy).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr.pos.le hr.one (by decide : 10 ≤ 30)) (width_pos F).le)
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.inter_subset_inter (Finset.Subset.refl _)
  intro z hz
  obtain ⟨l,_,hm⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨l.val,l.property,hm⟩

theorem Transport.input (h : Transport k n ε β α ξ f g T U b X O v e Y φ)
    (hr : Table.Room ε (level k)) (hs : 6*ε*level k ≤ Real.sqrt ε) :
    Input ε (level k) f g b (rowClass e) φ O := by
  have c := h.class_checks
  have d := h.cols.checks
  have r := h.scene.range
  exact ⟨h.prior,h.cols.paint,h.paint,h.row_ledger,h.col_ledger,h.separation Y,
    d.limits c h.order h.scene.left.toCandidates r.scale_left h.scene.right.toCandidates hr _ _,
    c.limits d h.sorted h.scene.right.toCandidates r.scale_right h.scene.left.toCandidates hr _ _,
    fun _ => h.fixed hr hs⟩

end Papers.Paper01.Many
