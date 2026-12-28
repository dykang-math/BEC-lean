module

public import Papers.Paper01.Coloring.AfterPadding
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

/-- The graph stays fixed. Only W is eligible, and every original vertex
continues to be watched even after it leaves W. -/
structure Ground (s K : ℝ) (P : SimpleGraph H) [DecidableRel P.Adj]
    (W : Finset H) (w : Watch H V) (ℓ k : ℕ) (R : ℝ) : Prop extends
    SizeData s K k ℓ R, AfterClique P k R where
  pool : W.card = ℓ*k
  ambient : (Fintype.card H:ℝ) ≤ 2*s*k
  budget : ∀ m, m ≤ ℓ → Budget w s K m
  tests : ∀ Z ∈ w.tests, (Z.card:ℝ) ≤ 3*k
  neighbors : ∀ x, ((w.nbr x).card:ℝ) ≤ 3*k

omit [Fintype H] in
theorem Problem.mapped_tests (h : Problem s γ β G Γ n T B)
    (e : V ↪ H) (hk : (Fintype.card I:ℝ) ≤ 3/2*k) :
    ∀ Z ∈ (watch G e T ∅).tests, (Z.card:ℝ) ≤ 3*k := by
  intro Z hz
  obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.card_map]
  linarith only [h.tests _ hx,hk]

theorem Rare.ground (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β)
    (hr : Rare s G Γ n T B (popular L n)ᶜ C)
    (hi : Inflate s (Fintype.card I) γ β (popular L n).card (peak L n) (extras L n) R) :
    Ground s (Fintype.card I) (padded G (extras L n))
      (augmented (vacant (popular L n)ᶜ C) (extras L n))
      (watch G .inl T ∅) (peak L n) (popular L n).card R := by
  have ha := h.inflated_graph hi
  refine ⟨hi.toSizeData,ha.pad hi.largeR hi.dummy,Rare.augment_card hc hs.toReady hr,
    ?_, fun m hm => hc.budget hs.toSmallScale (Or.inl rfl)
      (hm.trans peak_upper) G .inl,h.mapped_tests .inl hi.many,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    have hd : (extras L n:ℝ) ≤ (popular L n).card :=
      Nat.cast_le.mpr (Nat.sub_le ..)
    have hp := hs.pos
    have hk := Nat.cast_nonneg (α := ℝ) (popular L n).card
    linarith only [hc.mean,hd,mul_le_mul_of_nonneg_left hi.many hp.le,
      mul_le_mul_of_nonneg_right hs.room hk,mul_le_mul_of_nonneg_right hs.large hk,hk]
  intro x
  rw [watch,Finset.card_map,G.card_neighborFinset_eq_degree]
  have hu := mul_le_mul_of_nonneg_right hs.beta
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [h.closed x,hu,hi.many,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem Rare.unpad (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (hr : Rare s G Γ n T B (popular L n)ᶜ C)
    (hp : Filled s (Fintype.card I) (padded G (extras L n))
      (augmented (vacant (popular L n)ᶜ C) (extras L n))
      (watch G .inl T ∅) (peak L n) (popular L n).card) :
    Completion s (Fintype.card I) G n T (popular L n) (vacant (popular L n)ᶜ C) :=
  (padded_extension G _ _).restore (fun _ hi => peak_interval hi)
    (hr.toBatch.vacant_card hc.total) (Rare.augment_card hc hs hr) hp

end Papers.Paper01.Coloring
