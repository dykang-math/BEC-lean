module

public import Papers.Paper01.ConstrainedPacking
public import Papers.Paper01.Definitions

@[expose] public section

namespace Papers.Paper01

open scoped Classical

/-- Real scale in the graph lemma, independent of the graphs. -/
def GraphParameters (σ ζ ζ' q : ℝ) : Prop :=
  0 < ζ ∧ ζ ≤ (Real.log σ) ^ (-(2 : ℝ)) ∧
  0 < ζ' ∧ ζ' ≤ (Real.log σ) ^ (-(2 : ℝ)) ∧
  q = min ζ ζ' ^ 5 ∧ σ ^ (-(1 : ℝ) / 1000) ≤ q

variable {V W : Type*}

def ForbiddenBounds [Fintype V] [Fintype W] (N : ℕ) (ζ ζ' : ℝ)
    (forbid : V → W → Prop) : Prop :=
  (∀ x, ((Finset.univ.filter fun v => forbid x v).card : ℝ) ≤ ζ ^ 5 * N / 4) ∧
  (∀ v, ((Finset.univ.filter fun x => forbid x v).card : ℝ) ≤ ζ' ^ 5 * N / 4)

/-- Z1. Only the first bound is required to be polynomial in the scale. -/
def GraphZ1 [Fintype V] [Fintype W] (Cdeg N : ℕ) (σ q B B' : ℝ)
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    Prop :=
  (G.maxDegree : ℝ) ≤ B ∧ (G'.maxDegree : ℝ) ≤ B' ∧
  q ^ (-(1000 : ℝ)) ≤ B ∧ q ^ (-(1000 : ℝ)) ≤ B' ∧
  B ≤ σ ^ Cdeg ∧ B * B' ≤ (1 + q / 4) * N

/-- Z2. Each vertex is paired with the average in the opposite graph. -/
def GraphZ2 [Fintype V] [Fintype W] (N : ℕ) (ζ ζ' : ℝ)
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    Prop :=
  (∀ x, (t G x : ℝ) * averageT G' ≤ (1 - ζ) * (N : ℝ) ^ 2) ∧
  (∀ v, (t G' v : ℝ) * averageT G ≤ (1 - ζ') * (N : ℝ) ^ 2)

/-- Z3. A marked vertex imposes no extra size restriction on a target set. -/
def GraphZ3 (Cocc : ℕ) (σ B B' : ℝ) (tests : Finset (GraphTest V W)) : Prop :=
  (∀ p ∈ tests, (p.1.card : ℝ) ≤ 2 * B ∧
    match p.2 with
    | .inl Z => (Z.card : ℝ) ≤ 2 * B'
    | .inr _ => True) ∧
  (∀ x, (testOccurrences tests x : ℝ) ≤ σ ^ Cocc)

def ExtraEdgeBounds [Fintype V] (q bound : ℝ) (E : V → Finset V) : Prop :=
  (∀ x, x ∉ E x ∧ ((E x).card : ℝ) ≤ q ^ 1000 * bound) ∧
  (∀ y, ((Finset.univ.filter fun x => y ∈ E x).card : ℝ) ≤ bound / q)

/-- Z4. Select the degree bound from the side carrying the extra edges. -/
def GraphZ4 [Fintype V] [Fintype W] (q B B' : ℝ) (extra : ExtraEdges V W) : Prop :=
  match extra with
  | .inl E => ExtraEdgeBounds q B E
  | .inr E => ExtraEdgeBounds q B' E

/-- The degree witnesses are shared by Z1, Z3 and Z4. All inputs precede the bijection. -/
def GraphPackingAt (Cdeg Cocc s₀ : ℕ) : Prop :=
  ∀ σ : ℝ, (s₀ : ℝ) ≤ σ → ∀ ζ ζ' q : ℝ, GraphParameters σ ζ ζ' q →
    ∀ N : ℕ, 0 < N → ∀ (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = N → Fintype.card W = N →
    ∀ (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]
      (forbid : V → W → Prop) (tests : Finset (GraphTest V W)) (extra : ExtraEdges V W)
      (B B' : ℝ),
      ForbiddenBounds N ζ ζ' forbid → GraphZ1 Cdeg N σ q B B' G G' →
      GraphZ2 N ζ ζ' G G' → GraphZ3 Cocc σ B B' tests → GraphZ4 q B B' extra →
      ConstrainedPacking σ G G' forbid tests extra

/-- Lemma 4.1. Fix the two polynomial exponents before choosing a uniform threshold. -/
def Lemma41 : Prop :=
  ∀ Cdeg Cocc : ℕ, ∃ s₀ : ℕ, 0 < s₀ ∧ GraphPackingAt Cdeg Cocc s₀

end Papers.Paper01
