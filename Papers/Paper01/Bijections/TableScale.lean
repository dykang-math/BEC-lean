module

public import Papers.Paper01.TableStatements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

open Filter

structure Room (ε T : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/128
  test : 1 ≤ T
  sqrt : ε*T ≤ Real.sqrt ε

def Wide (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] := 64 ≤ ε*width G

theorem Room.one (h : Room ε T) : ε ≤ 1 := by linarith [h.small]

theorem Room.shrink (h : Room ε T) {k : ℕ} (hk : 2 ≤ k) : ε^k ≤ ε/128 := by
  have hh := mul_le_mul_of_nonneg_right h.small h.pos.le
  apply le_trans (pow_le_pow_of_le_one h.pos.le h.one hk)
  linarith only [hh]

theorem Room.le_sqrt (h : Room ε T) : ε ≤ Real.sqrt ε :=
  (le_mul_of_one_le_right h.pos.le h.test).trans h.sqrt

theorem Room.test_inv (h : Room ε T) : T ≤ ε⁻¹ := by
  rw [← one_div,le_div_iff₀ h.pos,mul_comm]
  exact h.sqrt.trans (Real.sqrt_le_one.mpr h.one)

theorem wide_of_le {k : ℕ} (hk : k ≤ D G) (he : 0 < ε) (hw : 64 ≤ ε*k) :
    Wide ε G :=
  hw.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) he.le)

/-- No upper bound on the larger of the two widths is used. -/
theorem eventually_room :
    ∀ᶠ k : ℕ in atTop, Room (structuralEpsilon k) ((Real.log (k:ℝ))^2) ∧
      64 ≤ structuralEpsilon k*k := by
  have hl : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := fifth_root_tendsto.comp hl
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).comp hu
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop 64),hh.eventually_le_const zero_lt_one,
    epsilon_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/128)] with k hk hL hU hT he
  let L := Real.log (k:ℝ)
  let r := L ^ ((1:ℝ)/5)
  have hp := structuralEpsilon_pos k
  change 1 ≤ L at hL
  change 64 ≤ r at hU
  change r^20 * structuralEpsilon k ≤ 1 at hT
  have hr : r^5 = L := by
    rw [show r = L ^ ((1:ℝ)/5) from rfl,← Real.rpow_mul_natCast (zero_le_one.trans hL)]
    norm_num
  have ht : L^4 * structuralEpsilon k ≤ 1 := by
    rw [← hr,← pow_mul]
    exact hT
  refine ⟨⟨hp,he,one_le_pow₀ hL,?_⟩,?_⟩
  · change structuralEpsilon k * L^2 ≤ _
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    rw [mul_pow,← pow_mul,sq,mul_assoc]
    exact mul_le_of_le_one_right hp.le (by rw [mul_comm]; exact ht)
  have hlr : r^2 ≤ L := (pow_le_pow_right₀ (by linarith : 1 ≤ r)
    (by decide : 2 ≤ 5)).trans_eq hr
  calc
    (64:ℝ) ≤ -r + L + 1 := by nlinarith only [hlr,hU]
    _ ≤ Real.exp (-r + L) := Real.add_one_le_exp _
    _ = structuralEpsilon k * k := by
      rw [Real.exp_add,Real.exp_log (Nat.cast_pos.mpr hk)]
      rfl

end Papers.Paper01.Table
