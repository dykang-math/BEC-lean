module

public import Papers.Paper01.Coloring.EqualGround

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


/-- One choice of the rare classes, the graph, its available vertices, and
the common scale to be used by the matching or sampling argument. -/
structure Pool (s γ L β R : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : SimpleGraph I) (n : I → ℕ) (T : Finset (Finset V))
    (B : V → I → Prop) (C : I → Finset V) : Prop where
  rare : Rare s G Γ n T B (popular L n)ᶜ C
  count : ∀ x, (countAt s G (popular L n)ᶜ C x:ℝ) ≤ (s^8)⁻¹*Fintype.card I
  scale : Inflate s (Fintype.card I) γ β (popular L n).card (peak L n) (extras L n) R
  ground : Ground s (Fintype.card I) (padded G (extras L n))
    (augmented (vacant (popular L n)ᶜ C) (extras L n)) (watch G .inl T ∅)
    (peak L n) (popular L n).card R

theorem Problem.pool (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β) :
    ∃ R C, Pool s γ L β R G Γ n T B C := by
  obtain ⟨R,hi⟩ := hc.inflate hs h
  obtain ⟨C,hr,hu⟩ := h.rare_colors hc hs.toRoom
  exact ⟨R,C,hr,hu,hi,Rare.ground h hc hs hr hi⟩

theorem Pool.solve (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Ready s L β) (p : Pool s γ L β R G Γ n T B C)
    (hf : Filled s (Fintype.card I) (padded G (extras L n))
      (augmented (vacant (popular L n)ᶜ C) (extras L n))
      (watch G .inl T ∅) (peak L n) (popular L n).card) :
    Solvable s G Γ n T B :=
  h.complete hc hs p.rare p.count (Rare.unpad hc hs p.rare hf)

end Papers.Paper01.Coloring
