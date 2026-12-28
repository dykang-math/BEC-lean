module

public import Papers.Shared.GraphTheory.PairAssembly
public import Papers.Paper01.Coloring.PalettePool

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


open Papers.Shared.DenseMatching

/- Turn the involution into its two-element orbits. The index type for
Filled lives in Type even when the ambient graph has higher universe. -/
omit [Fintype H] [DecidableRel P.Adj] in
theorem pair_groups (hc : W.card = 2*k) (hp : Paired P W) :
    ∃ Y : Fin k → Finset H, Groups P W 2 Y := by
  obtain ⟨m,hm⟩ := hp
  let f := fun x => ({x,m x} : Finset H)
  let Q := W.image f
  have h₂ (Z : Finset H) (hz : Z ∈ Q) : Z.card = 2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.card_pair (hm x hx).2.2.1
  have hz (Z : Finset H) (h : Z ∈ Q) (x : H) (hx : x ∈ Z) : x ∈ W ∧ Z = f x := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_insert.mp hx with he|he
    · subst x
      exact ⟨hy,rfl⟩
    rw [Finset.mem_singleton.mp he]
    exact ⟨(hm y hy).1,by simp only [f,(hm y hy).2.1]; exact Finset.pair_comm _ _⟩
  have hu : Q.biUnion id = W := by
    ext x
    rw [Finset.mem_biUnion]
    exact ⟨by rintro ⟨Z,hz',hx⟩; exact (hz Z hz' x hx).1,
      fun h => ⟨f x,Finset.mem_image_of_mem _ h,Finset.mem_insert_self ..⟩⟩
  have hs := Finset.card_biUnion (s := Q) (t := id) (by
    intro Z hZ U hU hn
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      hn ((hz Z hZ x hx).2.trans (hz U hU x hx').2.symm))
  rw [hu,hc,Finset.sum_congr rfl (show ∀ Z ∈ Q, (id Z).card = 2 from h₂),
    Finset.sum_const,smul_eq_mul] at hs
  let e : Fin k ≃ ↥Q := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  refine ⟨fun i => (e i).val,fun i => h₂ _ (e i).property,
    fun i x hx => (hz _ (e i).property x hx).1,?_,?_⟩
  · intro x i j hi hj
    exact e.injective (Subtype.ext ((hz _ (e i).property x hi).2.trans
      (hz _ (e j).property x hj).2.symm))
  intro i x hx y hy
  obtain ⟨hx',he⟩ := hz _ (e i).property x hx
  rw [he] at hy
  rcases Finset.mem_insert.mp hy with hh|hh
  · subst y
    exact P.loopless.irrefl _
  rw [Finset.mem_singleton.mp hh]
  exact (hm x hx').2.2.2

omit [Fintype H] [DecidableRel P.Adj] in
theorem fill_pairs (hc : W.card = 2*k) (hp : Paired P W)
    (hl : 2 ≤ level s) (hk : 0 ≤ K) : Filled s K P W w 2 k := by
  obtain ⟨Y,h⟩ := pair_groups hc hp
  exact ⟨Fin k,inferInstance,Y,Fintype.card_fin _,h.short (by simpa using hl) hk⟩

end Papers.Paper01.Coloring
