module

public import Papers.Paper01.Coloring.PaletteWatch

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.Draws

open Coloring Filter

/-- Lemma 10.1, uniformly over all finite histories of positive mass.
Presenting the available vertices by an embedding also permits auxiliary vertices. -/
def Lemma101 : Prop :=
  ∀ {α : Type} (l : Filter α) (s γ β : α → ℝ), Regime l s γ β →
    ∀ᶠ a in l, ∀ (I W V Ω : Type) [Fintype I] [Fintype W] [Fintype V] [Fintype Ω]
      (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (n : I → ℕ) (T : Finset (Finset W)),
      SmallClasses (s a) (cutoff (γ a)) (β a) Γ n T →
      ∀ (G : SimpleGraph W) [DecidableRel G.Adj] (e : W ↪ V)
        (A : Finset W), Protected Γ n A →
      ∀ (m : ℕ), m ≤ topSize n →
      ∀ (p : Law Ω) (H : Ω → Prop) (hp : 0 < p.prob H)
        (d : Ω → Fin m → V) (S : Finset V) (P : ℝ),
        Controlled (p.after H hp) d S P → Light (watch G e T A) S P →
        (∀ x, p.cond (fun ω => fails (s a) ((G.neighborFinset x).map e) (d ω)) H ≤
          rareBound (s a)) ∧
        p.cond (fun ω => ¬ (watch G e T A).passes (s a) (Fintype.card I) (d ω)) H ≤
          ((s a)^12)⁻¹

theorem lemma101 : Lemma101 := by
  intro α l s γ β h
  filter_upwards [h.small] with a ha
  intro I W V Ω _ _ _ _ Γ _ n T hc G _ e A hA m hm p H hp d S P hd hw
  obtain ⟨hf,ht⟩ := hd.pass_bound (hc.budget ha hA hm G e) hw ha.large ha.log
  exact ⟨fun x => by rw [← p.after_prob H hp]; exact hf x,
    by rw [← p.after_prob H hp]; exact ht⟩

end Papers.Paper01
