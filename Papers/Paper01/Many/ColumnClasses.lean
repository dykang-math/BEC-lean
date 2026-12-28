module

public import Papers.Paper01.Many.SampleProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Table Coloring Papers.Shared.Relabel

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


variable {T : V → Finset (Finset V)} {S : Finset f.Node} {A : Finset f.Node}

variable {I : Type*} [Fintype I] {t : I → ℕ} {l : ℕ}

variable {ι : ↥g.Z ↪ I} {C : I → Finset ↥S} {b : ↥g.Z → Finset f.Node} {X : Finset V}

/-- The classes can use a proper subset of the candidate pairs. -/
structure Columns (k : ℕ) (α ξ : ℝ) (f : Frame G ε) (g : Frame F ε)
    (T : V → Finset (Finset V)) (b : ↥g.Z → Finset f.Node) (X : Finset V) : Prop where
  paint : Painted f b X
  sizes : ∀ j, D F ≤ f.Z.card + (b j).card ∧ ((b j).card:ℝ) ≤ 5*α*width F
  uncolored : ∀ A ∈ watched f T, ((A ∩ f.image X).card:ℝ) ≤ gap f g + ξ^30*width G
  checks : ClassTests f g T (level k) b

def unused (f : Frame G ε) (b : ↥g.Z → Finset f.Node) :=
  f.free \ Finset.univ.biUnion fun j => f.lift (b j)

def keep (ι : ↥g.Z ↪ I) (C : I → Finset ↥S) (j : ↥g.Z) : Finset f.Node :=
  (C (ι j)).image Subtype.val

omit [Fintype W] [Fintype I] in
theorem keep_size (e : Split t C) (ι : ↥g.Z ↪ I) (j : ↥g.Z) :
    (keep ι C j).card = t (ι j) := by
  rw [keep,Finset.card_image_of_injective _ Subtype.val_injective,e.card]

omit [Fintype W] [Fintype I] in
theorem keep_painted (ho : Partition k (restricted f.graph S) t (sampleTests f T S) C)
    (ι : ↥g.Z ↪ I) : Painted f (keep ι C) (unused f (keep ι C)) := by
  refine ⟨Finset.sdiff_subset,?_,?_,?_,?_⟩
  · intro j
    exact Finset.disjoint_left.mpr fun _ hx hj => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩)
  · intro x hx hn
    have hm := of_not_not (fun hu => hn (Finset.mem_sdiff.mpr ⟨hx,hu⟩))
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    exact ⟨j,hj⟩
  · intro i j u hi hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hj
    have he' : y = x := Subtype.ext he
    subst y
    exact ι.injective (ho.unique hx hy)
  intro i x hx y hy _
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact ho.free _ _ ha _ hb

omit [Fintype I] in
theorem keep_checks (ho : Solution k (restricted f.graph S) (g.links.map ι) t
    (sampleTests f T S) (fun _ _ => False) C) : ClassTests f g T (level k) (keep ι C) := by
  constructor
  · intro j U hu
    rw [keep,trace_inter_card]
    have he := ho.tests (ι j) (traceSet S U) (Finset.mem_image_of_mem _ hu)
    convert he using 3
    ext y
    simp
  intro i j hij v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  rw [keep,trace_inter_card,← restricted_neighbors]
  have he := ho.nearby (ι j) (ι i) (SimpleGraph.map_adj_apply.mpr hij.symm) a ha
  convert he using 3
  ext y
  simp

omit [Fintype W] in
theorem keep_all (e : Split t C) (ι : ↥g.Z ↪ I) (hc : Fintype.card I = g.Z.card) :
    Disjoint (f.image (unused f (keep ι C))) S := by
  have hb := ((Fintype.bijective_iff_injective_and_card ι).mpr
    ⟨ι.injective,(Fintype.card_coe _).trans hc.symm⟩).2
  apply Finset.disjoint_left.mpr
  intro v hv hs
  obtain ⟨x,hx,hu⟩ := Frame.mem_image.mp hv
  obtain ⟨i,hi⟩ := e.cover ⟨v,hs⟩
  obtain ⟨j,rfl⟩ := hb i
  have hk : v ∈ keep ι C j := Finset.mem_image.mpr ⟨_,hi,rfl⟩
  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,Frame.mem_lift.mpr ⟨v,hk,hx⟩⟩)

end Papers.Paper01.Many
