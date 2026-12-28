module

public import Papers.Paper01.Many.EvenSpread
public import Papers.Paper01.Parts.LightTests
public import Papers.Shared.GraphTheory.InducedTests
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

theorem EvenSpread.upper (e : EvenSpread t l) (i : I) :
    (t i:ℝ)*Fintype.card I ≤ l + (Fintype.card I:ℝ) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => e.near i j)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,e.sum,
    Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_one,mul_comm] at ht
  exact_mod_cast ht

theorem Scene.column_min (h : Scene k n ε β α ξ f g) (u : Order ξ f g l)
    (e : EvenSpread t l) (hc : Fintype.card I = quota ξ f g) (i : I) :
    D F ≤ f.Z.card + t i := by
  rw [add_comm]
  exact e.lower (by rw [hc]; exact h.total_lower u) i

theorem Scene.column_limit (h : Scene k n ε β α ξ f g) (u : Order ξ f g l)
    (e : EvenSpread t l) (hc : Fintype.card I = quota ξ f g) (i : I) :
    (t i:ℝ) ≤ 5*α*width F := by
  have hh := e.upper i
  rw [hc] at hh
  have h₀ : (1:ℝ) ≤ quota ξ f g := Nat.one_le_cast.mpr h.quota_pos
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h₀)
  linarith only [hh,h.total_upper u,h₀,
    mul_le_mul_of_nonneg_right (h.range.room h.real_width') (zero_le_one.trans h₀)]

theorem Scene.maximum_size (h : Scene k n ε β α ξ f g) (u : Order ξ f g l)
    (e : EvenSpread t l) (hc : Fintype.card I = quota ξ f g) :
    (topSize t:ℝ) ≤ 2*width F := by
  have hb : topSize t ≤ 2 * D F := by
    apply Finset.sup_le
    intro i _
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    change _ ≤ 2 * width F
    linarith only [h.column_limit u e hc i,
      mul_le_mul_of_nonneg_right h.range.alpha_small (width_pos F).le,width_pos F]
  unfold width
  exact_mod_cast hb

theorem Scene.test_card (h : Scene k n ε β α ξ f g) (ho : Ordered f T) :
    (f.tests T).card ≤ 6*(D F)^2 := by
  apply ho.count (Nat.succ_pos _)
  · rw [h.card]
    have hn := h.order_le
    unfold width at hn
    exact_mod_cast hn
  have hr := h.rows_bound
  unfold width at hr
  exact_mod_cast hr

end Papers.Paper01.Many
