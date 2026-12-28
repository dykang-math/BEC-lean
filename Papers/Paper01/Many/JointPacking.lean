module

public import Papers.Paper01.Many.JointExtra
public import Papers.Paper01.GraphPackingProof

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts

open Parts Table Scales Filter Papers.Shared

variable {V W : Type*} [Fintype W]

/-- A reverse family only needs to contain the appropriate fixed rectangle for
each possible realization of a forward test. -/
def Reverses (F : SimpleGraph W) [DecidableRel F.Adj]
    (L : Finset (GraphTest V W)) (R : Finset (GraphTest W V)) :=
  ∀ e : V ≃ W, ∀ p ∈ L, (testTarget F e p.2,Sum.inl p.1) ∈ R

omit [Fintype W] in
theorem inverse_packs {G : SimpleGraph V} {F : SimpleGraph W} {e : W ≃ V}
    (hp : IsPacking F G e) : IsPacking G F e.symm := by
  intro x y hxy h'
  apply hp _ _ h'
  simpa only [e.apply_symm_apply]

theorem turn [Fintype V] {k : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    [DecidableRel F.Adj] {L : Finset (GraphTest V W)} {R : Finset (GraphTest W V)}
    {ban : V → W → Prop} {E : V → Finset V} (hr : Reverses F L R)
    (hp : ConstrainedPacking k F G (Function.swap ban) R (.inr E)) :
    ConstrainedPacking k G F ban L (.inl E) := by
  obtain ⟨e,hp,hb,he,ht⟩ := hp
  change IsPacking F (addListedEdges G E) e at he
  refine ⟨e.symm,inverse_packs hp,?_,inverse_packs he,?_⟩
  · intro x
    have h : ¬ban (e (e.symm x)) (e.symm x) := hb (e.symm x)
    rwa [e.apply_symm_apply] at h
  intro p h
  rw [rectangleHits_symm]
  exact ht (testTarget F e.symm p.2,Sum.inl p.1) (hr e.symm p h)

def Packable (k : ℕ) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
    {n : ℕ} {f : Frame G (structuralEpsilon k)} {g : Frame F (structuralEpsilon k)}
    {T : V → Finset (Finset V)} {X : Finset V} {b : ↥g.Z → Finset f.Node}
    {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ},
    Grid k n (structuralEpsilon k) (psi k) (decay 4 k) (decay 3 k) f g T b X O v →
    ∀ (L : Finset (GraphTest (Point X v) g.Node)) (R : Finset (GraphTest g.Node (Point X v))),
    Reverses g.graph L R →
    (k = D G → GraphZ3 12 k (jointCap (decay 3 k) g) (width F) L) →
    (k = D F → GraphZ3 12 k (width F) (jointCap (decay 3 k) g) R) →
    ConstrainedPacking k (joint G X v) g.graph (jointBan (decay 3 k) f g b X v)
      L (.inl (extraFans f X v))

theorem joint_packing : ∀ᶠ k : ℕ in atTop, Packable k := by
  obtain ⟨k₀,_,h⟩ := lemma41 2 12
  filter_upwards [joint_parameters,eventually_ge_atTop k₀] with k hp hk
  intro V W _ _ G _ F _ n f g T X b O v m L R hr hl hu
  let ξ := decay 3 k
  let β := psi k
  have hpack := h k (Nat.cast_le.mpr hk)
  rcases m.scene.either with hG|hF
  · exact hpack _ _ _ hp _ m.scene.units_pos _ _ m.joint_order rfl _ _ _ _ _ _ _
      m.bans (m.forward_z1 hG) m.triangles (hl hG) m.fans
  apply turn hr
  have hp' : GraphParameters k (ξ^5) (β^8/2) (ξ^25) :=
    ⟨hp.2.2.1,hp.2.2.2.1,hp.1,hp.2.1,by rw [min_comm]; exact hp.2.2.2.2.1,hp.2.2.2.2.2⟩
  exact hpack _ _ _ hp' _ m.scene.units_pos _ _ rfl m.joint_order _ _ _ _ _ _ _
    ⟨m.bans.2,m.bans.1⟩ (m.reverse_z1 hF) ⟨m.triangles.2,m.triangles.1⟩ (hu hF) m.fans

end Papers.Paper01.Many
