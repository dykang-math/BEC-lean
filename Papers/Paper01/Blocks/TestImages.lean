module

public import Papers.Paper01.Blocks.SparseImages
public import Papers.Paper01.Blocks.ThinRectangle

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

universe u

variable {P J : Type*} {X V : Type u} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

variable [Fintype J]

variable {U : Finset X} {Z : Finset V} {tst : GraphTest X V}

theorem Chosen.test_light (h : Chosen D G F B B' R T E σ π) (hq : 0 < q)
    (ht : tst ∈ T) : Light (D.layout σ) q tst.1 := by
  intro j
  refine ⟨(D.bounds j).1,?_⟩
  rcases (tst.1 ∩ rowsAt (D.layout σ) j).eq_empty_or_nonempty with hz|hz
  · rw [hz,Finset.card_empty,Nat.cast_zero]; positivity
  exact le_of_not_gt fun hb => h.j3 j ⟨tst,ht,hz,Or.inl hb⟩

theorem Chosen.test_thin (h : Chosen D G F B B' R T E σ π) (hq : 0 < q)
    (ht : tst ∈ T) (hz : Z ∈ candidates (D.layout σ) π F tst.2) :
    Thin (D.layout σ) π q tst.1 Z := by
  refine ⟨h.test_light hq ht,?_⟩
  intro j hu
  rcases tst with ⟨U,W|z⟩
  · change Z ∈ ({W} : Finset (Finset V)) at hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact le_of_not_gt fun hb => h.j3 j ⟨_,ht,hu,Or.inr hb⟩
  change Z ∈ (colsAt (D.layout σ) π (D.slot (σ.symm z))).image
    (fun w => F.neighborFinset w) at hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  have he : Seen D (star G T E) σ j (support (U,Sum.inr z)) :=
    seen_support ht hu
  have hm := he z ((mem_support ..).mpr (Or.inr rfl))
  exact h.target_bound (linked_symm _ _ _ ((mem_exposed ..).mp hm)) hv

theorem Chosen.test_mass (h : Chosen D G F B B' R T E σ π) (hq : 0 < q)
    (ht : tst ∈ T) (hz : Z ∈ candidates (D.layout σ) π F tst.2) :
    entryMass (D.layout σ) (rectangle (D.layout σ) π tst.1 Z) ≤
      (tst.1.card : ℝ) * Z.card / Fintype.card P + 11*q^2 := by
  rw [← blockMass_entries]
  rcases tst.1.eq_empty_or_nonempty with he|he
  · rw [he]
    simp [blockMass]
    positivity
  obtain ⟨x,hx⟩ := he
  let j := D.slot (σ.symm x)
  have hu : (tst.1 ∩ rowsAt (D.layout σ) j).Nonempty :=
    ⟨x,Finset.mem_inter.mpr ⟨hx,(mem_rows ..).mpr rfl⟩⟩
  apply le_of_not_gt
  intro hb
  have hl := h.test_light hq ht
  apply h.j45 j
  refine Or.inl (Or.inl ⟨tst,ht,hu,?_⟩)
  rcases tst with ⟨U,W|z⟩
  · change Z ∈ ({W} : Finset (Finset V)) at hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨hl,hb⟩
  change Z ∈ (colsAt (D.layout σ) π (D.slot (σ.symm z))).image
    (fun w => F.neighborFinset w) at hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨v,hv,hl,hb⟩

end Papers.Paper01.Blocks
