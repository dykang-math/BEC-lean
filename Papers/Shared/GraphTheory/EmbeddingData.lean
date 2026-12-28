module

public import Papers.Shared.GraphTheory.EmbeddingScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {x y z : V} {w v : W} {i : I} {R : Finset V} {C D : V → Finset W} {g : V → W}

/-- Input for embedding an active subset X of the guest. The anchor
    vertices A have prescribed lists L. All other rows start unrestricted. -/
structure EmbeddingData (H : SimpleGraph V) [DecidableRel H.Adj]
    (G : SimpleGraph W) [DecidableRel G.Adj] (I : Type) [Fintype I] where
  U : I → Finset W
  X : Finset V
  A : Finset V
  L : V → Finset W
  f : V → I
  d : ℕ
  c : ℕ
  p : ℝ
  γ : ℝ
  ρ : ℝ
  τ : ℝ
  ζ : ℝ
  ε : ℝ
  η : ℝ
  β : ℝ
  degree : H.maxDegree ≤ d
  parts : System G U c ε η
  assignment : Allocation H G U X A L f c ε p γ β
  rates : EmbeddingScale d c p γ ρ τ ζ ε
  extra : β ≤ ρ/2

def EmbeddingData.ordinary (b : EmbeddingData H G I) (i : I) :=
  rows b.f (b.X \ b.A) i

/-- The sets C are maintained even for already placed vertices.
    Used host vertices are excluded only when choosing an actual image. -/
structure EmbeddingState (b : EmbeddingData H G I) (R : Finset V)
    (C : V → Finset W) (g : V → W) : Prop where
  sub : R ⊆ b.X
  inj : Set.InjOn g R
  part : ∀ y ∈ R, g y ∈ b.U (b.f y)
  lists : ∀ y ∈ R, y ∈ b.A → g y ∈ b.L y
  adj : ∀ x ∈ R, ∀ y ∈ R, H.Adj x y → G.Adj (g x) (g y)
  region : ∀ y ∈ b.X, C y ⊆ b.U (b.f y)
  allowed : ∀ y ∈ b.A, C y ⊆ b.L y
  links : ∀ y ∈ b.X, ∀ w ∈ C y, ∀ z ∈ R, H.Adj y z → G.Adj w (g z)
  width : ∀ y ∈ b.X, Regular.width b.p (hitsIn H y R)*b.c ≤ ((C y).card:ℝ)
  charge : ∀ i, Charged H R (b.ordinary i) (b.U i) C b.c b.ζ

variable (b : EmbeddingData H G I)

theorem EmbeddingData.part_size (i : I) : ((b.U i).card:ℝ) ≤ 2*b.c := by
  exact_mod_cast (show (b.U i).card ≤ 2*b.c from (b.parts.size i).2.trans
    (by have := b.rates.size;omega))

theorem EmbeddingData.row_size (i : I) : ((b.ordinary i).card:ℝ) ≤ 2*b.c := by
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card
    (rows_mono (f := b.f) (i := i) (show b.X \ b.A ⊆ b.X from Finset.sdiff_subset))))
  apply (b.assignment.load i).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [b.extra,b.rates.small]) (Nat.cast_nonneg _)

theorem EmbeddingData.member (h : y ∈ b.ordinary i) : y ∈ b.X ∧ b.f y = i :=
  ⟨(Finset.mem_sdiff.mp (mem_rows.mp h).1).1,(mem_rows.mp h).2⟩

theorem EmbeddingData.start [Nonempty W] :
    ∃ C g, EmbeddingState b ∅ C g := by
  let C (y : V) := if y ∈ b.A then b.U (b.f y) ∩ b.L y else b.U (b.f y)
  refine ⟨C,fun _ => Classical.arbitrary W,Finset.empty_subset _,by simp,
    by simp,by simp,by simp,?_,?_,by simp,?_,?_⟩
  · intro y _
    unfold C
    split
    · exact Finset.inter_subset_left
    exact Finset.Subset.refl _
  · intro y hy
    simp only [C,ite_eq_left hy]
    exact Finset.inter_subset_right
  · intro y _
    simp only [hitsIn,Finset.filter_empty,Finset.card_empty]
    by_cases hy : y ∈ b.A
    · simp only [C,ite_eq_left hy]
      apply le_trans _ (b.assignment.room y hy)
      exact mul_le_mul_of_nonneg_right
        (by simp only [width,zero_add,pow_one]; linarith only [b.rates.dense]) (Nat.cast_nonneg _)
    simp only [C,ite_eq_right hy]
    exact le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (width_le b.rates.dense b.rates.upper _)) (Nat.cast_le.mpr (b.parts.size _).1)
  intro i
  apply Charged.start
  intro y h
  have he := mem_rows.mp h
  simp only [C,ite_eq_right (Finset.mem_sdiff.mp he.1).2,he.2]

end Papers.Shared.Regular
