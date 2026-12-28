module

public import Papers.Shared.Probability.DensitySurvival
public import Papers.Paper01.Coloring.PrepareReserve

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

open Blocks
variable {Q : ℝ} {b : ℕ → ℝ} {p : Law (Fin ℓ → H)} {q r j : ℕ}

def nearArcs (P : SimpleGraph H) [DecidableRel P.Adj] (S : Finset H) (x : H) :=
  edgePairs P (S ∩ P.neighborFinset x) (S ∩ P.neighborFinset x)

theorem nearArcs_mem {z : H × H} {x : H} :
    z ∈ nearArcs P S x ↔ (z.1 ∈ S ∧ P.Adj x z.1) ∧
      (z.2 ∈ S ∧ P.Adj x z.2) ∧ P.Adj z.1 z.2 := by
  simp only [nearArcs,mem_edgePairs,Finset.mem_inter,SimpleGraph.mem_neighborFinset,and_assoc]

theorem nearArcs_survive (y : Fin ℓ → H) (x : H) (z : H × H) :
    z ∈ nearArcs P (survivors S y) x ↔ z ∈ nearArcs P S x ∧
      ¬chosen z.1 y ∧ ¬chosen z.2 y := by
  simp only [nearArcs_mem,survivors,Finset.mem_sdiff,chosen]
  tauto

theorem near_mean (h : Fair P S b Q⁻¹ p) (x : H) :
    p.avg (fun y => (localCount P (survivors S y) x:ℝ)) = localCount P S x * (1-2*Q⁻¹) := by
  apply h.arc_mean (E := nearArcs P S x) (F := fun w => nearArcs P (survivors S w) x)
    _ (fun w => nearArcs_survive w x)
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := nearArcs_mem.mp hz
  exact ⟨h₁.1,h₂.1,h₃⟩

def nearRatio (P : SimpleGraph H) [DecidableRel P.Adj] (Q : ℝ) (S : Finset H) (x : H) :=
  (localCount P S x:ℝ)/(Q*(Q-1))

theorem near_ratio_mean (h : Fair P S b Q⁻¹ p) (hq : 4 ≤ Q) (x : H) :
    p.avg (fun w => nearRatio P (Q-1) (survivors S w) x) = nearRatio P Q S x :=
  two_ratio_mean hq p _ (near_mean h x)

theorem near_change (hq : 4 ≤ Q) (hw : (S.card:ℝ) ≤ R*Q) (hl : (ℓ:ℝ) ≤ R)
    (y : Fin ℓ → H) (x : H) :
    |nearRatio P (Q-1) (survivors S y) x - nearRatio P Q S x| ≤ 8*R^2/Q := by
  apply pair_ratio_change hq hw hl y (E := nearArcs P S x)
    (F := nearArcs P (survivors S y) x)
  · intro z hz
    obtain ⟨h₁,h₂,_⟩ := nearArcs_mem.mp hz
    exact Finset.mem_product.mpr ⟨h₁.1,h₂.1⟩
  · exact fun z hz => ((nearArcs_survive _ _ _).mp hz).1
  exact fun z hz h₁ h₂ => (nearArcs_survive _ _ _).mpr ⟨hz,h₁,h₂⟩

end Papers.Paper01.Coloring
