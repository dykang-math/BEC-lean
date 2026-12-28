module

public import Papers.Paper01.Bijections.TableExtension

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ} {f : Frame G ε} {b : J → Finset f.Node} {X : Finset V}
  {i : ↥f.Z} {j : J} {u v : f.Node} {x y : V}

def chart (f : Frame G ε) (b : J → Finset f.Node) (X : Finset V) : Side V ↥f.Z J where
  part := fun i => cluster G ε i.val
  batch := fun j => f.lift (b j)
  fixed := X

/-- Unsent pair nodes are ignored, so a larger candidate matching can
be used for a partial coloring. Every unreserved singleton is sent. -/
structure Painted (f : Frame G ε) (b : J → Finset f.Node) (X : Finset V) : Prop where
  outside : X ⊆ f.free
  reserved : ∀ j, Disjoint X (f.lift (b j))
  all : ∀ x ∈ f.free, x ∉ X → ∃ j, x ∈ f.lift (b j)
  unique : ∀ ⦃j j' u⦄, u ∈ b j → u ∈ b j' → j = j'
  proper : ∀ j, f.graph.IsIndepSet (b j : Set f.Node)

def chosen (f : Frame G ε) (b : J → Finset f.Node) (i : ↥f.Z) :=
  f.image (cluster G ε i.val) ∩ Finset.univ.biUnion b

theorem pair_in_part (hf : Candidates f γ a) (hs : Scale ε γ)
    (hu : u ∈ f.image (cluster G ε i.val)) :
    u.val ⊆ cluster G ε i.val ∧ u.val.card = 2 := by
  obtain ⟨x,hx,hc⟩ := Frame.mem_image.mp hu
  obtain ⟨e,he,hh⟩ := hf.locate hs i.property hx hc
  rw [hh]
  exact ⟨hf.inside i.property he, by
    rw [ends,Finset.card_insert_of_notMem (by simpa using
      ((hf.matching _ i.property).edge e he).1),Finset.card_singleton]⟩

omit [Fintype J] in
theorem Painted.classes (h : Painted f b X) (hf : Candidates f γ a)
    (hs : Scale ε γ) (hu : u ∈ b j) (hv : v ∈ b j)
    (he : u ∈ f.image (cluster G ε i.val)) (he' : v ∈ f.image (cluster G ε i.val)) :
    u = v := by
  obtain ⟨x,hx,hc⟩ := Frame.mem_image.mp he
  obtain ⟨y,hy,hd⟩ := Frame.mem_image.mp he'
  exact Frame.heavy_unique (h.proper j) hu hv i.property
    ⟨x,hx,hs.heavy_inside (hf.centers.low i.property) hc⟩
    ⟨y,hy,hs.heavy_inside (hf.centers.low i.property) hd⟩

omit [Fintype J] in
theorem Painted.at_cell (h : Painted f b X) (hf : Candidates f γ a)
    (hs : Scale ε γ) (hu : u ∈ b j) (he : u ∈ f.image (cluster G ε i.val)) :
    cluster G ε i.val ∩ f.lift (b j) = u.val := by
  ext x
  constructor
  · intro ht
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp ht
    obtain ⟨v,hv,hv'⟩ := Frame.mem_lift.mp hx'
    have eq := h.classes hf hs hu hv he (Frame.mem_image.mpr ⟨x,hv',hx⟩)
    exact eq.symm ▸ hv'
  exact fun hx => Finset.mem_inter.mpr
    ⟨(pair_in_part hf hs he).1 hx,Frame.mem_lift.mpr ⟨u,hu,hx⟩⟩

omit [Fintype J] in
theorem Painted.divided (h : Painted f b X) (hf : Candidates f γ a)
    (hs : Scale ε γ) : Divided (chart f b X) := by
  refine ⟨fun i k _ hi hk => Subtype.ext
    (hf.centers.separate hs i.property k.property hi hk),?_,?_,h.reserved,?_,?_⟩
  · intro j l x hj hl
    obtain ⟨u,hu,hx⟩ := Frame.mem_lift.mp hj
    obtain ⟨v,hv,hy⟩ := Frame.mem_lift.mp hl
    exact h.unique hu (hf.unique hs hx hy ▸ hv)
  · intro i
    exact Finset.disjoint_left.mpr fun _ hx => mem_outside.mp (h.outside hx) _ i.property
  · intro x
    by_cases hx : x ∈ X
    · exact .inl hx
    by_cases hu : x ∈ f.free
    · exact .inr (.inr (h.all x hu hx))
    rw [Frame.free,mem_outside] at hu
    push Not at hu
    obtain ⟨z,hz,hc⟩ := hu
    exact .inr (.inl ⟨⟨z,hz⟩,hc⟩)
  intro i j he
  obtain ⟨x,hx⟩ := he
  obtain ⟨hc,ht⟩ := Finset.mem_inter.mp hx
  obtain ⟨u,hu,hx⟩ := Frame.mem_lift.mp ht
  have ha : u ∈ f.image (cluster G ε i.val) := Frame.mem_image.mpr ⟨x,hx,hc⟩
  rw [chart,h.at_cell hf hs hu ha]
  exact (pair_in_part hf hs ha).2

end Papers.Paper01.Table
