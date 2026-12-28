module

public import Papers.Paper01.Many.ColumnData

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

/-- Section 8. The second frame supplies only the centers of its columns.
Its matching field is completely unrestricted. -/
def ColumnsAt (s₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
    s₀ ≤ s H F → D H * A F ≤ n+1 →
    (n:ℝ) ≤ (1 + 2 * delta (d H F)) * ↑(D H * A F) →
    averageDeficit H ≤ delta (d H F) → 3*psi (s H F)^8 ≤ averageDeficit F →
    let k := s H F
    let ε := structuralEpsilon k
    let α := decay 4 k
    let ξ := decay 3 k
    ∀ (f : Frame H ε) (g : Frame F ε) (T : V → Finset (Finset V)),
    Centers H ε (α^2) f.Z → Centers F ε (ξ^4) g.Z →
    (∀ z ∈ f.Z, Pairs Hᶜ (cluster H ε z) (f.M z)) →
    (∀ z ∈ f.Z, (f.M z).card = (cluster H ε z).card - D H) →
    Ordered f T → ∃ b X, Many.Columns k α ξ f g T b X

def Lemma81 : Prop := ∃ s₀ : ℕ, 0 < s₀ ∧ ColumnsAt s₀

/-- Lemma 8.1. One partial coloring achieves U1, U2 and U3 simultaneously. -/
theorem lemma81 : Lemma81 := by
  have hp := lemma64 atTop (fun k : ℕ => (k:ℝ))
    (fun k => (decay 4 k)^2/4) (fun k => 2*Many.tolerance k) Many.column_regime
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (Many.eventually_hierarchy.and (Many.eventually_accurate.and hp)))
  refine ⟨a,(ha a le_rfl).1,?_⟩
  intro n V W _ _ hn hw G F _ _ hs hd hu hl hr
  obtain ⟨_,h,he,hp'⟩ := ha (s G F) hs
  intro _ _ _ _ f g T hf hg hm hc ho
  exact Many.prepare_columns (f := f) (g := g) h he hp' hn hw hd hu hl hr hf hg hm hc ho

end Papers.Paper01
