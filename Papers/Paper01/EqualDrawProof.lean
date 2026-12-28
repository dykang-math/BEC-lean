module

public import Papers.Paper01.Coloring.DrawInduction
public import Papers.Shared.Probability.DrawHit
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.Draws

open Coloring

/-- Lemma 10.2 with an explicit threshold. The same ordered sample is
independent in the graph, has exact marginals, and satisfies the prefix cap. -/
def Lemma102 : Prop :=
  ∀ R : ℝ, 16 ≤ R → ∀ ℓ Q : ℕ, 3 ≤ ℓ → (ℓ:ℝ) ≤ R → R^10 ≤ (Q:ℝ) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = ℓ*Q → (∀ x, (G.degree x:ℝ) + 1 ≤ (1+2/R^6)*Q) →
      (G.cliqueNum:ℝ) ≤ (1-1/(8*R))*Q →
      ∃ p : Law (Fin ℓ → V),
        (∀ w, 0 < p.mass w → Function.Injective w ∧ ∀ i j, ¬ G.Adj (w i) (w j)) ∧
        (∀ x, p.prob (fun w => x ∈ Finset.univ.image w) = 1/(Q:ℝ)) ∧
        StepBound p id (fun j => 2/((j:ℝ)*Q))

theorem lemma102 : Lemma102 := by
  intro R hR ℓ Q hℓ hl hQ V _ G _ hn hd hω
  obtain ⟨p,hp⟩ := draw_uniform hR hQ hℓ hl hn hd hω
  refine ⟨p,fun w hw => ⟨(hp.clean w hw).inj, (hp.clean w hw).free⟩,?_,hp.cap⟩
  intro x
  rw [one_div]
  exact hp.eq x (Finset.mem_univ _)

/-- A single law works simultaneously for the equal-marginal and single-draw estimates. -/
theorem controlled_fair {V : Type*} [Fintype V] {G : SimpleGraph V} {W : Finset V}
    {Q : ℝ} {ℓ : ℕ} {p : Law (Fin ℓ → V)} (hq : 0 < Q)
    (hp : Fair G W (nextCap Q) Q⁻¹ p) : Controlled p id W Q := by
  refine ⟨hq,fun w hw => (hp.clean w hw).mem,?_⟩
  intro i hi y hy x
  exact (hp.cap i hi y hy x).trans
    (div_le_div_of_nonneg_right (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hq.le))

end Papers.Paper01
