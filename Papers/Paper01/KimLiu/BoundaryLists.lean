module

public import Papers.Paper01.KimLiu.ResidualAllocation
public import Papers.Paper01.KimLiu.ManyReduction

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Regular
variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {X S T : Finset V} {B : Finset W} {f : V → W} {x y : V} {w : W}
  {d n M J Z r t a k : ℕ} {γ p ε δ η ρ : ℝ}

/-- Free vertices that see the images of all previously placed
    neighbors. The list is formed inside the residual host. -/
def boundaryList (H : SimpleGraph V) (G : SimpleGraph W)
    (S : Finset V) (f : V → W) (B : Finset W) (x : V) : Finset ↥B :=
  Finset.univ.filter fun w => ∀ y ∈ S, H.Adj x y → G.Adj w.val (f y)

omit [Fintype W] [DecidableRel H.Adj] [DecidableRel G.Adj] in
theorem mem_boundaryList {u : ↥B} : u ∈ boundaryList H G S f B x ↔
    ∀ y ∈ S, H.Adj x y → G.Adj u.val (f y) := by
  simp [boundaryList]

omit [Fintype V] [DecidableRel H.Adj] in
theorem Dense.induced (h : Dense d (Fintype.card W) G) (B : Finset W)
    (x : ↥B) (U : Finset ↥B) :
    miss (G.induce (B : Set W)) x U ≤ hostMiss d (Fintype.card W) := by
  apply le_trans _ (h.missing rfl x.val B)
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  exact fun y hy => Finset.mem_filter.mpr ⟨y.property,(Finset.mem_filter.mp hy).2⟩

theorem Dense.boundary (h : Dense d (Fintype.card W) G) (S : Finset V)
    (f : V → W) (B : Finset W) :
    Eligible H S (boundaryList H G S f B) d (Fintype.card W) := by
  intro x _
  let U := H.neighborFinset x ∩ S
  let F (y : V) := B.filter fun w => ¬ G.Adj (f y) w
  have hu : (U.biUnion F).card ≤ U.card * hostMiss d (Fintype.card W) := by
    apply Finset.card_biUnion_le.trans
    simpa only [Finset.sum_const,smul_eq_mul,miss,hostMiss,F] using
      Finset.sum_le_sum (s := U) fun y _ => h.missing rfl (f y) B
  apply le_trans _ hu
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro u hu
  have excluded {α : Type} [Fintype α] {D : Finset α} {u : α}
      (h : u ∈ Finset.univ \ D) : u ∉ D := (Finset.mem_sdiff.mp h).2
  have ht := excluded hu
  rw [mem_boundaryList] at ht
  push Not at ht
  obtain ⟨y,hy,e,hn⟩ := ht
  exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_inter.mpr
    ⟨(H.mem_neighborFinset _ _).mpr e,hy⟩,Finset.mem_filter.mpr ⟨u.property,fun e => hn e.symm⟩⟩

end Papers.Paper01.KimLiu
