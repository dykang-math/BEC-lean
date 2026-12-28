module

public import Papers.Shared.Probability.GreedyIndependent

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W Z : Finset V} {m : ℕ} {Q D A a : ℝ} {b : ℕ → ℝ}
  {p : Law (Fin m → V)}

def onPool (S : Finset V) (w : Fin m → ↥S) : Fin m → V := fun i => w i

omit [Fintype V] in
theorem onPool_earlier {i : Fin m} {w u : Fin m → ↥S} {z : Fin m → V}
    (hz : Earlier i (onPool S u) z) : Earlier i (onPool S w) z ↔ Earlier i w u := by
  exact ⟨fun h j hj => Subtype.ext ((h j hj).trans (hz j hj).symm),
    fun h j hj => (congrArg Subtype.val (h j hj)).trans (hz j hj)⟩

theorem onPool_step {q : Law (Fin m → ↥S)} (hb : ∀ n, 0 ≤ b n)
    (h : StepBound q id b) : StepBound (q.push (onPool S)) id b := by
  rw [step_iff] at h ⊢
  intro i hi z x
  simp only [Law.push_prob,id_eq]
  by_cases he : ∃ u : Fin m → ↥S, Earlier i (onPool S u) z
  · obtain ⟨u,hu⟩ := he
    simp only [onPool_earlier hu]
    by_cases hx : x ∈ S
    · have hh (w : Fin m → ↥S) : onPool S w i = x ↔ w i = ⟨x,hx⟩ :=
        ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      simp only [hh]
      exact h i hi u _
    rw [q.prob_of_none (E := fun w => onPool S w i = x ∧ Earlier i w u)
      (fun w _ hw => hx (hw.1 ▸ (show onPool S w i ∈ S from (w i).property)))]
    exact mul_nonneg (hb _) (q.prob_nonneg _)
  rw [q.prob_of_none (E := fun w => onPool S w i = x ∧ Earlier i (onPool S w) z)
    (fun w _ hw => he ⟨w,hw.2⟩)]
  exact mul_nonneg (hb _) (q.prob_nonneg _)

omit [DecidableRel G.Adj] in
theorem lift_fair {q : Law (Fin m → ↥S)}
    (h : Fair (G.induce (S : Set V)) Finset.univ b a q) (hb : ∀ n, 0 ≤ b n) :
    Fair G S b a (q.push (onPool S)) := by
  refine ⟨⟨?_,onPool_step hb h.cap⟩,?_⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := Law.push_support hy
    have hc := h.clean w hw
    exact ⟨fun i => (w i).property,
      fun _ _ he => hc.inj (Subtype.ext he),fun i j h => hc.free i j
        (SimpleGraph.induce_adj.mpr h)⟩
  intro x hx
  have he (w : Fin m → ↥S) : chosen x (onPool S w) ↔ chosen (⟨x,hx⟩ : ↥S) w := by
    simp only [chosen,Finset.mem_image,Finset.mem_univ,true_and]
    exact exists_congr fun i => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [inclusion,Law.push_prob]
  simp only [he]
  exact h.eq _ (Finset.mem_univ _)

end Papers.Shared.Draws
