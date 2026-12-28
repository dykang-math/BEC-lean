module

public import Papers.Paper01.KimLiu.AnchorAssignment
public import Papers.Shared.GraphTheory.ClusterAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Regular
variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {R : SimpleGraph I} {U : I → Finset W}
  {X S A D : Finset V} {i : I} {x y z : V}
  {d n m k c a r t M K J Z : ℕ} {δ ε η p e γ : ℝ} {f : V → I}

variable {L : V → Finset W} {B : Finset W} {C : Finset I}

variable [Nonempty I] {ρ : ℝ}

omit [Fintype V] [Fintype I] [Nonempty I] in
theorem population_rows (X : Finset V) (f : V → I) (i : I) :
    population X f {i} = (rows f X i).card := by
  simp [population,rows]

theorem anchor_colors (s : Regular.System G U c ε η) (hη : η ≤ p)
    (room : ClusterRoom n d (Fintype.card I) c δ p)
    (hd : H.maxDegree ≤ d) (hb : ∀ x B, miss G x B ≤ hostMiss d n)
    (hl : Eligible H S L d n)
    (ha : 4*((d:ℝ)+1)*(anchors H S).card ≤ γ*Fintype.card I*c)
    (hc : 2 ≤ γ*c) :
    ∃ f, HomOn H (reduced G U ε p) (anchors H S) f ∧
      (∀ x ∈ anchors H S, p*c ≤ ((U (f x) ∩ L x).card:ℝ)) ∧
      (∀ i, (population (anchors H S) f {i}:ℝ) ≤ γ*c) := by
  have hs : Disjoint S (anchors H S) :=
    Finset.disjoint_left.mpr fun _ h h' => (mem_anchors.mp h').1 h
  obtain ⟨f,hf,hf',hpop⟩ := light_hom hd (room.range room.many) (room.dense s hη hb)
    (fun x => poor U (L x) c p) hs (fun x hx => room.poor_bound s (hl x hx)) ha hc
  exact ⟨f,hf,fun x hx => candidate_size (hf' _ hx),hpop⟩

theorem anchor_share (s : Regular.System G U c ε η) (hγ : γ ≤ 1/4)
    (hn : Fintype.card W ≤ n) :
    γ*c ≤ (n:ℝ)/(4*Fintype.card I) := by
  have hk : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ (by positivity)]
  have he : (Fintype.card I:ℝ)*c ≤ n := by exact_mod_cast s.total.trans hn
  linarith only [he,mul_le_mul_of_nonneg_right hγ (show 0 ≤ (Fintype.card I:ℝ)*c by positivity)]

theorem drift_share (s : Regular.System G U c ε η) {D : ℕ}
    (hd : (D:ℝ) ≤ η*c) :
    (Fintype.card W:ℝ)/Fintype.card I + D ≤ (1+2*η)*c := by
  have hk : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← le_sub_iff_add_le,div_le_iff₀ hk]
  linarith only [s.cover,mul_le_mul_of_nonneg_left hd hk.le]

end Papers.Paper01.KimLiu
