module

public import Papers.Paper01.Coloring.PoolGauge
public import Papers.Shared.Probability.LiftDraw
public import Papers.Paper01.EqualDrawProof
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


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

open Blocks
variable {Q : ℝ} {b : ℕ → ℝ} {p : Law (Fin ℓ → H)} {q r j : ℕ}

theorem induced_zone (P : SimpleGraph H) [DecidableRel P.Adj] (S : Finset H)
    (x : ↥S) : (P.induce (S : Set H)).degree x + 1 ≤ (S ∩ zone P x.val).card := by
  rw [← card_zone]
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro y hy
  refine Finset.mem_inter.mpr ⟨y.property,mem_zone.mpr ?_⟩
  exact (mem_zone.mp hy).imp (fun h => congrArg Subtype.val h) SimpleGraph.induce_adj.mp

theorem induced_clique {γ : ℝ} (hq : 0 < Q) (hg : γ ≤ 1) (hl : 64 ≤ γ*Q)
    (hs : ∀ x ∈ S, (localCount P S x:ℝ) ≤ (1-γ)*Q^2) :
    ((P.induce (S : Set H)).cliqueNum:ℝ) < (1-γ/4)*Q := by
  obtain ⟨Z,hz,he⟩ := (P.induce (S : Set H)).exists_isNClique_cliqueNum
  have hw : Z.image Subtype.val ⊆ S := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact x.property
  have hc : P.IsClique ↑(Z.image Subtype.val) := by
    intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact SimpleGraph.induce_adj.mp (hz ha hb (fun h => hne (congrArg Subtype.val h)))
  have hm := no_large_clique hq hg hl hs hw hc
  rwa [Finset.card_image_of_injective _ Subtype.val_injective,he] at hm

theorem quota_large (hr : 64 ≤ R) (hq : R^10 ≤ Q) :
    4 ≤ Q ∧ 1/(2*R) ≤ 1 ∧ 64 ≤ 1/(2*R)*Q := by
  have hp : 0 < R := by linarith
  have ho : 1 ≤ R := by linarith
  have hh := (pow_le_pow_right₀ ho (by decide : 3 ≤ 10)).trans hq
  have hl : 128*R ≤ Q := by
    apply le_trans _ hh
    linarith only [mul_le_mul_of_nonneg_right
      (by nlinarith : 128 ≤ R^2) hp.le]
  refine ⟨by linarith,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith

omit [Fintype V] in
theorem Under.light (h : Under P w R Q S) (hq : 0 < Q) : Light w S Q := by
  constructor
  · intro Z hZ
    rw [Finset.inter_comm]
    exact (div_le_iff₀ hq).mp (h (.inl ⟨Z,hZ⟩))
  intro x
  rw [Finset.inter_comm]
  exact (div_le_iff₀ hq).mp (h (.inr (.inl x)))

omit [Fintype V] in
theorem Under.draw (h : Under P w R q S) (hr : 64 ≤ R) (hq : R^10 ≤ (q:ℝ))
    (hl : 3 ≤ ℓ) (hu : (ℓ:ℝ) ≤ R) (hc : S.card = ℓ*q) :
    ∃ p : Law (Fin ℓ → H), Fair P S (nextCap q) (q:ℝ)⁻¹ p := by
  obtain ⟨ht,hg,hm⟩ := quota_large hr hq
  have hp : (0:ℝ) < q := by linarith
  have hd (x : ↥S) :
      ((P.induce (S : Set H)).degree x:ℝ)+1 ≤ (1+2/R^6)*q := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]
    apply le_trans (Nat.cast_le.mpr (induced_zone P S x))
    rw [Nat.cast_one]
    exact (div_le_iff₀ hp).mp (h (.inr (.inr (.inl x.val))))
  have hs (x : H) (_ : x ∈ S) : (localCount P S x:ℝ) ≤ (1-1/(2*R))*(q:ℝ)^2 := by
    have hh : nearRatio P q S x ≤ 1-1/(2*R) := h (.inr (.inr (.inr x)))
    unfold nearRatio at hh
    refine ((div_le_iff₀ (mul_pos hp (by linarith))).mp hh).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hg)
  have ha := induced_clique hp hg hm hs
  rw [div_div,show 2*R*4=8*R by ring] at ha
  have hn : Fintype.card ↥(S : Set H) = ℓ*q := (Fintype.card_coe S).trans hc
  obtain ⟨p,hp'⟩ := draw_uniform (by linarith : 16 ≤ R) hq hl hu hn hd ha.le
  exact ⟨_,lift_fair hp' (by intro i; unfold nextCap; positivity)⟩

end Papers.Paper01.Coloring
