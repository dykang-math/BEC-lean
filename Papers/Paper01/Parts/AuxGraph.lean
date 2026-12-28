module

public import Papers.Paper01.Parts.Candidates

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε}
  {z x y : V} {u v : f.Node} {i : V × V}

def Heavy (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (x z : V) :=
  ε^15 * width G < into G x (cluster G ε z)

def Frame.heavy (f : Frame G ε) (u : f.Node) (z : V) :=
  ∃ x ∈ u.val, Heavy G ε x z

def Frame.common (f : Frame G ε) (u v : f.Node) :=
  ∃ z ∈ f.Z, f.heavy u z ∧ f.heavy v z

def Frame.link (f : Frame G ε) (u v : f.Node) :=
  ∃ x ∈ u.val, ∃ y ∈ v.val, G.Adj x y

/-- The auxiliary graph keeps all represented edges and joins units heavy in a common part. -/
def Frame.graph (f : Frame G ε) : SimpleGraph f.Node where
  Adj u v := u ≠ v ∧ (f.link u v ∨ f.common u v)
  symm := by
    constructor
    rintro u v ⟨hne,⟨x,hx,y,hy,he⟩|⟨z,hz,hu,hv⟩⟩
    · exact ⟨hne.symm,Or.inl ⟨y,hy,x,hx,he.symm⟩⟩
    exact ⟨hne.symm,Or.inr ⟨z,hz,hv,hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Frame.image (f : Frame G ε) (S : Finset V) :=
  Finset.univ.filter fun u : f.Node => ∃ x ∈ u.val, x ∈ S

def Frame.lift (f : Frame G ε) (I : Finset f.Node) := I.biUnion Subtype.val

theorem Frame.mem_image {S : Finset V} :
    u ∈ f.image S ↔ ∃ x ∈ u.val, x ∈ S := by simp [image]

theorem Frame.mem_lift {I : Finset f.Node} :
    x ∈ f.lift I ↔ ∃ u ∈ I, x ∈ u.val := Finset.mem_biUnion

theorem Candidates.independent (h : Candidates f γ a) (u : f.Node)
    (hx : x ∈ u.val) (hy : y ∈ u.val) : ¬ G.Adj x y := by
  rcases Frame.cases u with ⟨w,_,he⟩|⟨z,hz,i,hi,he⟩
  · rw [he,Finset.mem_singleton] at hx hy
    rw [hx,hy]; exact G.loopless.irrefl _
  have hn := (h.matching z hz).edge i hi
  rw [he,ends,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact G.loopless.irrefl _
  · exact hn.2
  · exact fun e => hn.2 e.symm
  exact G.loopless.irrefl _

theorem Candidates.edge (h : Candidates f γ a)
    (hx : x ∈ u.val) (hy : y ∈ v.val) (he : G.Adj x y) : f.graph.Adj u v :=
  ⟨fun e => h.independent v (e ▸ hx) hy he,Or.inl ⟨x,hx,y,hy,he⟩⟩

theorem Candidates.lift_independent (h : Candidates f γ a)
    {I : Finset f.Node} (hi : f.graph.IsIndepSet I) :
    G.IsIndepSet (f.lift I) := by
  intro x hx y hy _ he
  obtain ⟨u,hu,hx⟩ := Frame.mem_lift.mp hx
  obtain ⟨v,hv,hy⟩ := Frame.mem_lift.mp hy
  have ha := h.edge hx hy he
  exact hi hu hv ha.ne ha

theorem Frame.heavy_unique {I : Finset f.Node} (hi : f.graph.IsIndepSet I)
    (hu : u ∈ I) (hv : v ∈ I) (hz : z ∈ f.Z) (he : f.heavy u z) (hg : f.heavy v z) :
    u = v := by
  by_contra hn
  exact hi hu hv hn ⟨hn,Or.inr ⟨z,hz,he,hg⟩⟩

end Papers.Paper01.Parts
