module

public import Papers.Paper01.Coloring.EqualParameters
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

open Blocks

variable {d : ℕ}

theorem padded_degree_left (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) :
    (padded G d).degree (.inl v) ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_surjOn Sum.inl
  rintro (x|x) hx
  · exact ⟨x,(G.mem_neighborFinset ..).mpr (((padded G d).mem_neighborFinset ..).mp hx),rfl⟩
  have hf := ((padded G d).mem_neighborFinset ..).mp hx
  simp [padded] at hf

theorem padded_degree_right (G : SimpleGraph V) (d : ℕ) (v : Fin d) :
    (padded G d).degree (.inr v) + 1 ≤ d := by
  rw [← card_zone]
  apply le_trans (b := (Finset.univ : Finset (Fin d)).card) _
    (by rw [Finset.card_univ,Fintype.card_fin])
  apply Finset.card_le_card_of_surjOn Sum.inr
  rintro (x|x) hx
  · rcases mem_zone.mp hx with he|he
    · cases he
    simp [padded] at he
  exact ⟨x,Finset.mem_univ _,rfl⟩

theorem padded_t_left (G : SimpleGraph V) (d : ℕ) (v : V) :
    t (padded G d) (.inl v) ≤ t G v := by
  rw [← around_card,← around_card]
  apply Finset.card_le_card_of_surjOn (Prod.map Sum.inl Sum.inl)
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,he⟩ := (Finset.mem_filter.mp hp).2
  cases x with
  | inr => simp [padded] at hx
  | inl x =>
    cases y with
    | inr => simp [padded] at hy
    | inl y =>
      exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy,he⟩,rfl⟩

theorem AfterClique.pad (h : AfterClique G k R) (hr : 64 ≤ R)
    (hd : (d:ℝ) ≤ (1-R⁻¹)*k) :
    AfterClique (padded G d) k R := by
  have hp : 0 < R := by linarith
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hh : (d:ℝ) ≤ k :=
    hd.trans (mul_le_of_le_one_left hk (sub_le_self _ (by positivity)))
  have h₀ (v : Fin d) : ((padded G d).degree (.inr v):ℝ)+1 ≤ d := by
    exact_mod_cast padded_degree_right G d v
  constructor
  · rintro (v|v)
    · exact (add_le_add_left (Nat.cast_le.mpr (padded_degree_left G d v)) 1).trans (h.closed v)
    exact ((h₀ v).trans hh).trans (le_mul_of_one_le_left hk
      (le_add_of_nonneg_right (by positivity)))
  rintro (x|x)
  · exact ((Nat.cast_le (α := ℝ)).mpr (padded_t_left G d x)).trans (h.tri x)
  have ha := (Nat.cast_le (α := ℝ)).mpr (t_le_degree_sq (padded G d) (.inr x))
  rw [Nat.cast_pow] at ha
  have hv := (le_add_of_nonneg_right zero_le_one).trans (h₀ x)
  apply ha.trans
  rw [sq,sq,← mul_assoc]
  exact mul_le_mul (hv.trans hd) (hv.trans hh) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hd)

end Papers.Paper01.Coloring
