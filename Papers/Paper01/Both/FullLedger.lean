module

public import Papers.Paper01.Both.ColorBoard
public import Papers.Paper01.Bijections.TableInput

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Relabel Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}


variable {b₀ : ↥g.Z → Finset f.Node} {d₀ : ↥f.Z → Finset g.Node}
  {S : V → Finset (Finset V)} {T : W → Finset (Finset W)}

omit [Fintype W] in
/-- A full coloring uses every outside vertex and every candidate pair. -/
theorem painted {L : ℝ}
    (h : Partition L f.graph u (f.tests S) b₀) : Painted f b₀ ∅ := by
  refine ⟨Finset.empty_subset _,fun _ => Finset.disjoint_empty_left _,?_,?_,?_⟩
  · intro x hx _
    obtain ⟨j,hj⟩ := h.cover (f.single x hx)
    exact ⟨j,Frame.mem_lift.mpr ⟨_,hj,Finset.mem_singleton_self x⟩⟩
  · exact fun _ _ _ hu hv => h.unique hu hv
  exact fun j _ hu _ hv _ => h.free j _ hu _ hv

theorem Board.chosen_full (h : Board k n ε β f g) (p : Split u b₀) (i : ↥f.Z) :
    (chosen f b₀ i).card = (f.M i.val).card := by
  have he : Finset.univ.biUnion b₀ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨j,hj⟩ := p.cover x
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
  rw [chosen,he,Finset.inter_univ]
  exact h.first.image_cluster_eq h.range.scale i.property

theorem Board.ledger (h : Board k n ε β f g) (m : Margins β f g O t)
    (p : Split u b₀) (q : Split t d₀) :
    Ledger f g b₀ d₀ O := by
  intro i
  rw [q.card,h.chosen_full p]
  have := h.first.fits.eq i
  have := m.account i
  omega

def emptyMap (V W : Type*) : ↥(∅ : Finset V) ≃ ↥(∅ : Finset W) :=
  Fintype.equivOfCardEq (by simp)

/-- The first side was colored without restrictions. Its actual classes
determine all forbidden colors on the second side. -/
theorem Board.input (h : Board k n ε β f g) (he : Room ε (level k))
    (m : Balanced β f g O t) (r : Balanced β g f (Function.swap O) u)
    (hs : Ordered f S) (ht : Ordered g T)
    (p : Solution k f.graph g.links u (f.tests S) (fun _ _ => False) b₀)
    (q : Solution k g.graph f.links t (g.tests T) (barred f g b₀ t) d₀) :
    Input ε (level k) f g b₀ d₀ (emptyMap V W) O := by
  have cp := ClassTests.of_solution p
  have cq := ClassTests.of_solution q
  exact ⟨fun x => (Finset.notMem_empty x.val x.property).elim,
    painted p.toPartition,painted q.toPartition,h.ledger m.toMargins p.toSplit q.toSplit,
    h.swap.ledger r.toMargins q.toSplit p.toSplit,separate q.toSplit q.permitted _ _,
    cp.limits cq hs h.first.toCandidates h.range.scale h.second.toCandidates he _ _,
    cq.limits cp ht h.second.toCandidates h.range.scale h.first.toCandidates he _ _,
    fun hne => (Finset.not_nonempty_empty hne).elim⟩

end Papers.Paper01.Both
