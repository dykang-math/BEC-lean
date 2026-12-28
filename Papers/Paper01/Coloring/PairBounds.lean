module

public import Papers.Paper01.Coloring.PairGroups
public import Papers.Paper01.Coloring.CliqueGap
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.DenseMatching

theorem SizeData.scale_pairs (h : SizeData s K k ℓ R) :
    4096 ≤ k ∧ 64 ≤ R⁻¹*(k:ℝ) ∧ R⁻¹ ≤ 1/64 ∧ (R^6)⁻¹ ≤ R⁻¹/4 := by
  have hr := h.largeR
  have ho : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hq : 64*R ≤ R^2 := by nlinarith
  have hm := hq.trans ((pow_le_pow_right₀ ho (by decide : 2 ≤ 2000)).trans h.separate)
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (4096:ℝ) ≤ k by linarith)
  · rw [← div_eq_inv_mul,le_div_iff₀ hp]
    exact hm
  · rw [one_div]
    exact inv_anti₀ (by norm_num) hr
  rw [← one_div,← one_div,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (show R*4 ≤ R^2 by linarith).trans (pow_le_pow_right₀ ho (by decide : 2 ≤ 6))

theorem AfterClique.pair_bounds (h : AfterClique P k R) (hs : SizeData s K k ℓ R) :
    ∃ d : ℕ, 31*k ≤ 32*d ∧ P.cliqueNum ≤ d ∧
      (∀ x, d+(zone P x).card ≤ 2*k) ∧ (∀ x, 32*(zone P x).card ≤ 33*k) := by
  obtain ⟨hk,hl,hr,hq⟩ := hs.scale_pairs
  have hm : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let d := ⌈(1-R⁻¹/4)*(k:ℝ)⌉₊
  have hd : (1-R⁻¹/4)*(k:ℝ) ≤ d := Nat.le_ceil _
  have he := mul_le_mul_of_nonneg_right hr hm.le
  have ht := mul_le_mul_of_nonneg_right hq hm.le
  refine ⟨d,?_,?_,?_,?_⟩
  · exact_mod_cast (show 31*(k:ℝ) ≤ 32*d by linarith)
  · exact Nat.cast_le (α := ℝ) |>.mp
      ((clique_bound hm (by linarith) hl h.tri).le.trans hd)
  · intro x
    have hc : (1-R⁻¹/4)*(k:ℝ) + (zone P x).card ≤ 2*k := by
      rw [card_zone,Nat.cast_add,Nat.cast_one]
      linarith only [h.closed x,ht]
    have hu : (zone P x).card ≤ 2*k := by
      have hh : 0 ≤ (1-R⁻¹/4)*(k:ℝ) := mul_nonneg (by linarith) hm.le
      exact_mod_cast (show ((zone P x).card:ℝ) ≤ 2*k by linarith)
    have hp : d ≤ 2*k-(zone P x).card := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hu,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hc]
    omega
  intro x
  rw [card_zone]
  exact_mod_cast (show 32*((P.degree x:ℝ)+1) ≤ 33*k by linarith only [h.closed x,he,ht,hm])

theorem AfterClique.pairing (h : AfterClique P k R) (hs : SizeData s K k ℓ R)
    (hc : W.card = 2*k) :
    Paired P W ∨ ∃ A B d, Papers.Shared.DenseMatching.Split P W A B d ∧ 31*k ≤ 32*d := by
  obtain ⟨d,hd,ha,hz,_⟩ := h.pair_bounds hs
  have hl (x : H) (_ : x ∈ W) : d+(zone P x ∩ W).card ≤ W.card :=
    (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_left) d).trans
      ((hz x).trans hc.ge)
  rcases paired_or_split (by rw [hc]; exact even_two_mul _) (by omega) hl ha with h'|⟨A,B,h'⟩
  · exact Or.inl h'
  exact Or.inr ⟨A,B,d,h',hd⟩

end Papers.Paper01.Coloring
