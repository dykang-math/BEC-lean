module

public import Papers.Paper01.Coloring.LabelCosts

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

omit [Fintype I] [DecidableRel Γ.Adj] in
theorem Partition.transport (h : Partition s G n T C) {e : Equiv.Perm I}
    (he : Moves F n e) (hs : ∀ i, Safe (disallow B C) (conflict s G C) Γ e i) :
    Solvable s G Γ n T B := by
  let D := fun i => C (e.symm i)
  have hc : Split n D := by
    refine ⟨fun i => ?_,fun x => ?_,fun x i j hi hj => e.symm.injective (h.unique hi hj)⟩
    · simpa only [D,h.card,e.apply_symm_apply] using (he.2 (e.symm i)).symm
    obtain ⟨i,hi⟩ := h.cover x
    exact ⟨e i,by simpa only [D,e.symm_apply_apply]⟩
  refine ⟨D,⟨hc,fun i => h.free (e.symm i),fun i => h.tests (e.symm i)⟩,?_,?_⟩
  · intro i
    have ha := not_not.mp ((hs (e.symm i)).1 : ¬ ¬ Permitted B C (e.symm i) (e (e.symm i)))
    rw [e.apply_symm_apply] at ha
    exact ha
  intro i j ha
  have ht : Compatible s G (C (e.symm i)) (C (e.symm j)) := by
    by_contra hf
    have hd : (conflict s G C).Adj (e.symm i) (e.symm j) :=
      ⟨fun he' => ha.ne (e.symm.injective he'),hf⟩
    apply (hs (e.symm i)).2 _ hd
    simpa only [e.apply_symm_apply]
  exact ht.1

theorem Problem.relabel (h : Problem s γ β G Γ n T B) (hp : Partition s G n T C)
    (hb : 0 ≤ β) {d g : ℝ}
    (hd : ∀ i, ((row (conflict s G C).Adj i).card:ℝ) ≤ d)
    (hg : ∀ i, (Γ.degree i:ℝ) ≤ g)
    (hs : ∀ i ∈ F, 2*(topSize n*(β*Fintype.card I))+d+2*d*g <
      ((peers F n i).card:ℝ))
    (h₁ : ∀ i ∉ F, Permitted B C i i)
    (h₂ : ∀ i ∉ F, ∀ j ∉ F, Γ.Adj i j → Compatible s G (C i) (C j)) :
    Solvable s G Γ n T B := by
  obtain ⟨e,he,hs'⟩ := (h.costs hp.toSplit hb hd hg).assign hs
    (fun i hi hn => hn (h₁ i hi))
    (fun i hi j hj hr ha => hr.2 (h₂ i hi j hj ha))
  exact hp.transport he hs'

end Papers.Paper01.Coloring
