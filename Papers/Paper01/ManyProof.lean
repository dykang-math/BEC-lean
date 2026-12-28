module

public import Papers.Paper01.Many.TableAssembly
public import Papers.Paper01.TableProof
public import Papers.Paper01.StructuralStatements

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared.GraphCounts

open Many Table Parts Scales Filter

/-- Proposition 3.3. Use the joint choice after constructing the first
color classes. The common threshold is independent of both graphs. -/
theorem proposition33 : Proposition33 := by
  obtain ⟨k₀,h₀,hc⟩ := lemma62
  obtain ⟨k₁,_,hc'⟩ := lemma81
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop k₀).and ((eventually_ge_atTop k₁).and
      (eventually_hierarchy.and (eventually_room.and (six_room.and choose_joint)))))
  refine ⟨a,h₀.trans_le (ha a le_rfl).1,?_⟩
  intro n V W _ _ hn hm G F _ _ hs hd hu hl hr
  obtain ⟨hk,hk',h,⟨he,_⟩,hsix,hj⟩ := ha (s G F) hs
  obtain ⟨f,g,m⟩ := choose_scene G F h hn hm hd hu hl hr
  obtain ⟨T,ht⟩ := f.grouping
  obtain ⟨U,hw⟩ := g.grouping
  obtain ⟨b,X,hb⟩ := hc' n V W hn hm G F hk' hd hu hl hr f g T m.left.centers
    m.right.centers m.left.matching m.left.exact_count ht
  obtain ⟨O,v,hm⟩ := m.make_grid hb ht
  obtain ⟨e,he'⟩ := hj hm hw
  obtain ⟨Y,φ,ht'⟩ := he'.transport
  have ha' := (pow_le_of_le_one h.alpha.le h.alpha_one (by decide : 2 ≠ 0)).trans h.alpha_le
  have hx := (pow_le_pow_of_le_one h.xi.le h.xi_one (by decide : 3 ≤ 4)).trans h.xi_pow
  obtain ⟨π,hπ,_⟩ := hc _ hk V W G F m.wide m.wide' _ _ _ _ f g
    (pow_pos h.alpha _) ha' (pow_pos h.xi _) hx m.left.toCandidates m.right.toCandidates
    b (rowClass e) X Y φ O (ht'.input he hsix)
  exact ⟨π,hπ⟩

end Papers.Paper01
