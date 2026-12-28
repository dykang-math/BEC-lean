module

public import Papers.Paper01.KimLiu.AnchorColors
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

/-- After the bound on the number of parts is known, enlarge the
    graph-size threshold once for all possible systems. -/
theorem BalanceScale.allocate (b : BalanceScale d Z J M r δ) (hz : 0 < Z) (K : ℕ) :
    ∃ N : ℕ, ∀ (V W I : Type) [Fintype V] [Fintype W] [Fintype I] [Nonempty I],
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
        (S : Finset V) (L : V → Finset W) (U : I → Finset W) (c : ℕ) (ε η p γ : ℝ),
      N ≤ Fintype.card V → Fintype.card I ≤ K →
      Fintype.card W = Fintype.card V - S.card →
      H.maxDegree ≤ d → Fintype.card V ≤ Z*(KimLiu.flex d H).card →
      M*S.card ≤ Fintype.card V →
      (∀ x B, miss G x B ≤ hostMiss d (Fintype.card V)) →
      Eligible H S L d (Fintype.card V) →
      Regular.System G U c ε η → η ≤ p → γ ≤ 1/4 →
      ClusterRoom (Fintype.card V) d (Fintype.card I) c δ p →
      4*((d:ℝ)+1)*(anchors H S).card ≤ γ*Fintype.card I*c →
      2 ≤ γ*c → (drift K d r:ℝ) ≤ η*c →
      ∃ f, Allocation H G U (Finset.univ \ S) (anchors H S) L f c ε p γ (2*η) := by
  obtain ⟨N,hN⟩ := b.extension hz K
  refine ⟨N,?_⟩
  intro V W I _ _ _ _ H G _ _ S L U c ε η p γ hn hk hw hd hf hs hb hl s hη hγ room ha hc he
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := anchor_colors s hη room hd hb hl ha hc
  obtain ⟨g,hg₁,hg₂,hg₃⟩ := hN V I H (reduced G U ε p) _ hn hk hd hf
    (room.range room.many) (room.dense s hη hb) S f hs hf₁
    (fun i => (hf₃ i).trans (anchor_share s hγ (by omega)))
  refine ⟨g,fun _ hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(mem_anchors.mp hx).1⟩,
    hg₁,fun x hx => ?_,fun i => ?_,fun i => ?_⟩
  · rw [hg₂ x hx];exact hf₂ x hx
  · rw [rows_congr hg₂,← population_rows]
    exact hf₃ i
  rw [← population_rows]
  apply (hg₃ i).trans
  rw [← hw]
  exact drift_share s he

end Papers.Paper01.KimLiu
