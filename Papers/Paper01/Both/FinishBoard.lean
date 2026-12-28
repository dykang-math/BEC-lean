module

public import Papers.Paper01.Both.FullLedger
public import Papers.Paper01.TableStatements

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Relabel Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}


variable {b₀ : ↥g.Z → Finset f.Node} {d₀ : ↥f.Z → Finset g.Node}
  {S : V → Finset (Finset V)} {T : W → Finset (Finset W)}

open Papers.Shared

theorem Board.pack_ordered (h : Board k n ε β f g)
    (hk : k = D G ∨ k = D F) (hp : PaletteAt k (ε^100/4) β)
    (he : Room ε (level k)) (hc : CompletionAt ε (level k) k)
    (ho : Fintype.card f.Node ≤ Fintype.card g.Node) : Packs G F := by
  obtain ⟨O,t,u,m,r⟩ := h.balanced
  obtain ⟨S,hs⟩ := f.grouping
  obtain ⟨T,ht⟩ := g.grouping
  obtain ⟨b₀,d₀,p,q⟩ := h.two_colors hk hp ho m r hs ht
  obtain ⟨e,pack,_⟩ := hc V W G F h.wide h.wide' (ε^100) (ε^100) (spread ε) (spread ε)
    f g h.range.gamma le_rfl h.range.gamma le_rfl h.first.toCandidates h.second.toCandidates
    b₀ d₀ ∅ ∅ (emptyMap V W) O (h.input he m r hs ht p q)
  exact ⟨e,pack⟩

theorem Board.pack (h : Board k n ε β f g)
    (hk : k = D G ∨ k = D F) (hp : PaletteAt k (ε^100/4) β)
    (he : Room ε (level k)) (hc : CompletionAt ε (level k) k) : Packs G F := by
  rcases le_total (Fintype.card f.Node) (Fintype.card g.Node) with ho|ho
  · exact h.pack_ordered hk hp he hc ho
  exact (h.swap.pack_ordered hk.symm hp he hc ho).symm

end Papers.Paper01.Both
