module

public import Papers.Paper01.Coloring.AllocateColors
public import Mathlib.Data.Finset.Preimage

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

  {e : V ↪ H}

def original (e : V ↪ H) (Z : Finset H) := Z.preimage e e.injective.injOn

structure Extension (G : SimpleGraph V) (X : Finset V) (P : SimpleGraph H)
    (W : Finset H) (e : V ↪ H) : Prop where
  mem : ∀ v, e v ∈ W ↔ v ∈ X
  adj : ∀ x y, G.Adj x y → P.Adj (e x) (e y)
  extra : ∀ x ∈ W, x ∉ Set.range e → ∀ y ∈ W, y ∉ Set.range e → x ≠ y → P.Adj x y

omit [Fintype H] [Fintype V] in
theorem mem_original {v : V} : v ∈ original e W ↔ e v ∈ W := Finset.mem_preimage

omit [Fintype H] [Fintype V] in
theorem original_inter (e : V ↪ H) (W : Finset H) (X : Finset V) :
    (original e W ∩ X).card ≤ (W ∩ X.map e).card :=
  Finset.card_le_card_of_injOn e
    (fun x hx => Finset.mem_inter.mpr ⟨mem_original.mp (Finset.mem_inter.mp hx).1,
      Finset.mem_map.mpr ⟨x,(Finset.mem_inter.mp hx).2,rfl⟩⟩) e.injective.injOn

omit [Fintype H] [Fintype V] [DecidableRel G.Adj] [DecidableRel P.Adj] in
theorem Extension.layers (he : Extension G X P W e)
    {Z : Finset H} (hz : Z ⊆ W) (hf : ∀ x ∈ Z, ∀ y ∈ Z, ¬ P.Adj x y) :
    (original e Z).card ≤ Z.card ∧ Z.card ≤ (original e Z).card+1 := by
  rw [original,Finset.card_preimage]
  refine ⟨Finset.card_filter_le ..,?_⟩
  have hh : (Z.filter fun x => x ∉ Set.range e).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    exact Classical.byContradiction (fun hn => hf x hx y hy
      (he.extra x (hz hx) hx' y (hz hy) hy' hn))
  exact (Finset.card_filter_add_card_filter_not (s := Z) (fun x => x ∈ Set.range e)).symm.le.trans
    (Nat.add_le_add_left hh _)

omit [Fintype H] [DecidableRel P.Adj] [Fintype V] [DecidableRel G.Adj] in
theorem Extension.project (he : Extension G X P W e)
    (hg : Groups P W ℓ Y') (hc : W.card = ℓ*Fintype.card J) :
    ∑ j, (original e (Y' j)).card = X.card := by
  let f := fun j => original e (Y' j)
  have ha : Finset.univ.biUnion f = X := by
    ext x
    rw [Finset.mem_biUnion,← he.mem]
    constructor
    · rintro ⟨j,_,hj⟩
      exact hg.mem j (mem_original.mp hj)
    intro hx
    obtain ⟨i,hi⟩ := hg.cover hc _ hx
    exact ⟨i,Finset.mem_univ _,mem_original.mpr hi⟩
  rw [← ha,Finset.card_biUnion (fun i _ j _ hn => Finset.disjoint_left.mpr
    (fun _ hi hj => hn (hg.unique (mem_original.mp hi) (mem_original.mp hj))))]

omit [Fintype H] [DecidableRel P.Adj] in
theorem Extension.checked (he : Extension G X P W e)
    (hg : EqualParts s K P W (watch G e T ∅) ℓ Y') (j : J) :
    GoodClass s K G T (original e (Y' j)) := by
  refine ⟨fun x hx y hy hxy =>
    hg.free j _ (mem_original.mp hx) _ (mem_original.mp hy) (he.adj x y hxy),?_,?_⟩
  · intro Z hz
    exact (Nat.cast_le.mpr (original_inter ..)).trans
      ((hg.checked j).tests (Z.map e) (Finset.mem_image_of_mem _ hz))
  apply le_trans _ (hg.checked j).few
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le
    (Finset.mem_filter.mp hx).2 (Nat.cast_le.mpr (original_inter e _ _))⟩

end Papers.Paper01.Coloring
