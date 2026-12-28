module

public import Papers.Paper01.KimLiu.CliqueRequests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Score of removing x as seen by all the degree constraints. -/
def prize {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W)
    (p : Tests W → ℝ) (x : W) := ∑ y ∈ B, if ¬ G.Adj y x then p (.inl y) else 0

variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

variable {Q : Finset (Marked W)} {b' : Marked W} {ρ γ : ℝ}

variable {P : Tests W → ℝ}

theorem prize_sum (G : SimpleGraph W) [DecidableRel G.Adj] (B S : Finset W) (P : Tests W → ℝ) :
    ∑ x ∈ S, prize G B P x = ∑ y ∈ B, P (.inl y) * miss G y S := by
  unfold prize
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,miss]

theorem request_sum (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W)
    (t : ℕ) (P : Tests W → ℝ) (b : Marked W) :
    ∑ j ∈ checks B t, P j * service G b j =
      (∑ x ∈ b.block, prize G B P x) +
        bonus G Prod.fst Prod.snd (requests B t) (fun j => P (.inr j)) b := by
  rw [checks,Finset.sum_disjSum,prize_sum,bonus,Finset.sum_filter]
  simp only [service,mul_ite,mul_one,mul_zero]

theorem request_total (hp : ∀ j ∈ checks B t, 0 ≤ P j) (hs : S ⊆ B)
    (hm : 0 < m) (hl : ((B \ S).card : ℝ) ≤ m*ρ) (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∑ j ∈ checks B t, P j * requestLevel G B m ρ γ j ≤
      (∑ x ∈ S, prize G B P x)/m + γ * (∑ j ∈ requests B t, P (.inr j)) := by
  rw [checks,Finset.sum_disjSum,prize_sum,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun y hy => ?_
    rw [requestLevel,mul_assoc,← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (hp _ (Finset.inl_mem_disjSum.mpr hy))
    have he := miss_add G y (show Disjoint (B \ S) S from Finset.sdiff_disjoint)
    rw [Finset.sdiff_union_of_subset hs] at he
    have hh : miss G y B ≤ (B \ S).card + miss G y S :=
      he.ge.trans (Nat.add_le_add_right (Finset.card_filter_le _ _) _)
    have hcast : (miss G y B:ℝ) ≤ (m:ℝ)*ρ + miss G y S :=
      le_trans (by exact_mod_cast hh) (add_le_add_left hl _)
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  · exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem centerRate_le {t R : ℕ} (hR : 0 < R) (ht : 0 < t) :
    centerRate t R (t*R) ≤ 1 := by
  have h₁ : (1:ℝ) ≤ ((t*R:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht hR
  have h₂ := one_le_pow₀ h₁ (n := t)
  have h₃ := lossFactor_pos R (t-1)
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₂
    (le_add_of_nonneg_right (by positivity)))

theorem service_range (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hm : 0 < m) (hd : ∀ x ∈ B, miss G x B ≤ m) (hb : b'.Ready G t S) :
    ∀ i ∈ checks B t, |requestLevel G B m ρ γ i - service G b' i - ρ| ≤ (t:ℝ)+3 := by
  rintro (x|j) hi
  · rw [requestLevel,service,abs_le]
    have h₁ : (miss G x B : ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast hd _ (Finset.inl_mem_disjSum.mp hi))
    have h₂ : (miss G x b'.block : ℝ) ≤ t := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hb.clique.card_eq.le
    have h₃ : (0:ℝ) ≤ (miss G x B:ℝ)/m := by positivity
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (miss G x b'.block)]
  rw [requestLevel,service,abs_le]
  split <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) t]

end Papers.Paper01.KimLiu
