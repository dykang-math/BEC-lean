module

public import Papers.Paper01.Coloring.PaletteInflation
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


/-- Numerical facts retained by both the matching and the sampling branches. -/
structure SizeData (s K : ℝ) (k ℓ : ℕ) (R : ℝ) : Prop where
  large : 8 ≤ s
  log : 384 ≤ Real.log s
  colors : 0 < K
  minColors : Real.sqrt s ≤ K
  many : K ≤ 3/2*k
  le : (k:ℝ) ≤ K
  largeR : 64 ≤ R
  upper : R ≤ s
  length : (ℓ:ℝ) ≤ R
  separate : R^2000 ≤ (k:ℝ)

structure Inflate (s K γ β : ℝ) (k ℓ d : ℕ) (R : ℝ) : Prop extends SizeData s K k ℓ R where
  closed : (1+β)*K ≤ (1+(R^6)⁻¹)*k
  tri : (1-γ)*K^2 ≤ (1-R⁻¹)*(k:ℝ)^2
  dummy : (d:ℝ) ≤ (1-R⁻¹)*k

theorem SmallClasses.inflate (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β)
    (h : Problem s γ β G Γ n T B) :
    ∃ R, Inflate s (Fintype.card I) γ β (popular L n).card (peak L n) (extras L n) R := by
  let k := (popular L n).card
  let K := Fintype.card I
  have hp : (0:ℝ) < K := Nat.cast_pos.mpr hc.colors
  have he : (K:ℝ)-k = (((popular L n)ᶜ).card:ℝ) := by
    rw [sub_eq_iff_eq_add,← Nat.cast_add,add_comm,Finset.card_add_card_compl]
  have hn : (k:ℝ) ≤ K := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hm := hc.majority hs.toReady
  have ht := hc.popular_many hs.toReady
  have hx : 0 < (extras L n:ℝ) → (K:ℝ)-k ≤ β*K := by
    rw [he,Nat.cast_pos,extras,Nat.sub_pos_iff_lt]
    exact hc.both_sizes hs.toReady
  obtain ⟨_,_,hb,hf⟩ := hc.peak_data hs.toReady
  have hd : K/L^7 ≤ (k:ℝ)-extras L n := by
    have ha : (bucket n (peak L n)).card ≤ k := Finset.card_le_card hb
    rw [extras,Nat.cast_sub ha,sub_sub_cancel]
    exact hf
  obtain ⟨R,hr,hR,hh,hg⟩ := hs.choice hp.le hm hn (he.trans_le ht) hx hd
  have h₁ : 64 ≤ R := by linarith [hs.huge]
  have h₂ : 0 < R := by linarith
  have hdg := inflated_degree hp.le hm h₂ hh (hs.beta_cost hR h₂.le)
  have hk : (K:ℝ) ≤ (1+(R^6)⁻¹)*k :=
    (le_mul_of_one_le_left hp.le (le_add_of_nonneg_right hs.betaPos.le)).trans hdg
  have hu : 2 ≤ γ*R := by
    linarith only [mul_le_mul_of_nonneg_left hr hs.gamma.le,hs.slack]
  have hl := ((Nat.cast_le (α := ℝ)).mpr (peak_upper (n := n) (L := L))).trans
    (hc.max_size hs.toReady)
  exact ⟨R,⟨⟨hs.large,hs.log,hp,h.colors,hm,hn,h₁,hR.trans hs.slow7,
    hl.trans (by linarith [hs.pos]),hs.many hR h₂.le h.colors hm⟩,hdg,
    inflated_edges hp.le h₁ hs.small hu hk,hg⟩⟩

/-- These two bounds hold in the ambient graph, even before excluding the
vertices which have already received rare colors. -/
structure AfterClique (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (R : ℝ) : Prop where
  closed : ∀ x, (G.degree x:ℝ)+1 ≤ (1+(R^6)⁻¹)*k
  tri : ∀ x, (t G x:ℝ) ≤ (1-R⁻¹)*(k:ℝ)^2

theorem Problem.inflated_graph {d : ℕ} (h : Problem s γ β G Γ n T B)
    (hi : Inflate s (Fintype.card I) γ β k ℓ d R) : AfterClique G k R :=
  ⟨fun x => (h.closed x).trans hi.closed, fun x => (h.triangles x).trans hi.tri⟩

end Papers.Paper01.Coloring
