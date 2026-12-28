module

public import Papers.Shared.Probability.GreedyIndependent
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W Z : Finset V} {m : ℕ} {Q D A a : ℝ} {b : ℕ → ℝ}
  {p : Law (Fin m → V)}

omit [DecidableRel G.Adj] in
theorem Fair.vertex_survival {x : V} (h : Fair G W b a p) (hx : x ∈ W) :
    p.prob (fun y => ¬ chosen x y) = 1-a := by
  rw [Law.prob]
  refine (p.avg_congr (g := fun y => 1-flag (chosen x y)) ?_).trans ?_
  · intro y _
    by_cases h : chosen x y <;> simp [flag,h]
  rw [p.avg_sub,p.avg_const]
  exact congrArg (1-·) (h.eq x hx)

omit [DecidableRel G.Adj] in
theorem Fair.edge_survival {x y : V} (h : Fair G W b a p)
    (hx : x ∈ W) (hy : y ∈ W) (he : G.Adj x y) :
    p.prob (fun w => ¬ chosen x w ∧ ¬ chosen y w) = 1-2*a := by
  rw [Law.prob]
  refine (p.avg_congr (g := fun w => 1-flag (chosen x w)-flag (chosen y w)) ?_).trans ?_
  · intro w hw
    have no : chosen x w → chosen y w → False := by
      intro h₁ h₂
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h₂
      exact (h.clean w hw).free i j he
    by_cases h₁ : chosen x w
    · simp [flag,h₁]
      exact no h₁
    by_cases h₂ : chosen y w <;> simp [flag,h₁,h₂]
  rw [p.avg_sub,p.avg_sub,p.avg_const]
  change 1-inclusion p x-inclusion p y = _
  rw [h.eq x hx,h.eq y hy]
  ring

theorem Law.avg_size {Ω I : Type*} [Fintype Ω] {p : Law Ω}
    {S : Finset I} {X : Ω → Finset I} (hs : ∀ ω, X ω ⊆ S)
    (ha : ∀ i ∈ S, p.prob (fun ω => i ∈ X ω) = a) :
    p.avg (fun ω => ((X ω).card:ℝ)) = S.card*a := by
  have he (ω : Ω) := (flag_card (X ω) (hs ω)).symm
  unfold Law.prob at ha
  simp_rw [he]
  rw [p.avg_sum S (fun i ω => flag (i ∈ X ω)),
    Finset.sum_congr rfl (g := fun _ => a) ha,Finset.sum_const,nsmul_eq_mul]

def survivors (W : Finset V) (y : Fin m → V) := W \ Finset.univ.image y

omit [Fintype V] in
theorem survivors_sub (W : Finset V) (y : Fin m → V) : survivors W y ⊆ W :=
  Finset.sdiff_subset

omit [Fintype V] [DecidableRel G.Adj] in
theorem Clean.survivors_size {y : Fin m → V} (hy : Clean G W y) :
    (survivors W y).card + m = W.card := by
  have hs : Finset.univ.image y ⊆ W := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hy.mem i
  have ht := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_image_of_injective _ hy.inj,Finset.card_univ,Fintype.card_fin] at ht
  exact ht

omit [DecidableRel G.Adj] in
theorem Fair.set_mean (h : Fair G W b a p) (Z : Finset V) :
    p.avg (fun y => ((survivors W y ∩ Z).card:ℝ)) =
      (W ∩ Z).card * (1-a) := by
  apply Law.avg_size (X := fun y => survivors W y ∩ Z)
    (fun y => Finset.inter_subset_inter_right (survivors_sub W y))
  intro x hx
  obtain ⟨hw,hz⟩ := Finset.mem_inter.mp hx
  simpa only [survivors,Finset.mem_inter,Finset.mem_sdiff,hw,hz,true_and,and_true,chosen]
    using h.vertex_survival hw

omit [DecidableRel G.Adj] in
theorem Fair.arc_mean (h : Fair G W b a p) {E : Finset (V × V)}
    (he : ∀ z ∈ E, z.1 ∈ W ∧ z.2 ∈ W ∧ G.Adj z.1 z.2) {F : (Fin m → V) → Finset (V × V)}
    (hf : ∀ w z, z ∈ F w ↔ z ∈ E ∧ ¬chosen z.1 w ∧ ¬chosen z.2 w) :
    p.avg (fun y => ((F y).card:ℝ)) = E.card * (1-2*a) := by
  apply Law.avg_size (X := F) (fun w z hz => ((hf w z).mp hz).1)
  intro z hz
  obtain ⟨hx,hy,hh⟩ := he z hz
  simpa only [hf,hz,true_and] using h.edge_survival hx hy hh

end Papers.Shared.Draws
