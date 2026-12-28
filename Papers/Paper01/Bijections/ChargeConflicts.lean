module

public import Papers.Paper01.Bijections.Footprints

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}

open Papers.Shared.Listed

variable {φ : ↥A.fixed ≃ ↥B.fixed} {σ τ : Sampled G F ε A B C}
  {r : Fill A B C} {c : Fill B A (Function.swap C)}

variable {D E : Finset (Tag V W I J)}

theorem Footprint.old_row (h : Footprint r c x u D) (ha : allowed F ε c)
    (hu : blocked G F φ x u) (hd : .inl (i,p,y) ∈ D) :
    payable G F ε A B φ C i p y D := by
  obtain ⟨rfl,hp,rfl⟩ := h.left hd
  exact .inl (.inr ⟨u,hp.target ha,hu,rfl⟩)

theorem Footprint.old_cert (h : Footprint r c x u D) (ha : allowed G ε r)
    (hb : allowed F ε c) (hu : blocked G F φ x u) : Certificate G F ε A B φ C D :=
  ⟨h.size.1,h.size.2.trans (by decide),fun _ _ _ hd => h.old_row hb hu hd,
    fun _ _ _ hd => h.swap.old_row ha ((blocked_swap φ).mpr hu) hd⟩

theorem Avoids.agrees (h : Avoids G F ε φ r c) (ha : allowed G ε r) (hb : allowed F ε c)
    (hn : New r c x u) : ¬blocked G F φ x u := by
  obtain ⟨D,hD⟩ := hn.footprint
  exact fun hu => h D (hD.old_cert ha hb hu) hD.observed

theorem Link.together (hp : Link r c i p x u) (ht : Link r c k t y v)
    (hc : Compliant F G ε c) (hs : Shape F ε B) (hx : x ≠ y) (hu : F.Adj u v) :
    together i p k t := by
  by_cases hn : i = k
  · subst k
    right
    have hne : p ≠ t := by
      rintro rfl
      exact hx (hp.1.same ht.1)
    have ha := hp.2
    have hb := ht.2
    rcases ha with ⟨j,rfl,_⟩|rfl
    · rcases hb with ⟨l,rfl,_⟩|rfl
      · exact ⟨rfl,rfl,hne⟩
      exact (hc.shared hs hp.1 ht.1 hp.2 hu).elim
    exact (hc.shared hs ht.1 hp.1 ht.2 hu.symm).elim
  exact .inl hn

theorem Link.mix (hp : Link r c i p x u) (ht : Placed c l (.inr y) v)
    (hr : Compliant G F ε r) (hc : Compliant F G ε c) (hx : G.Adj x y) (hu : F.Adj u v) :
    y ∈ mixSet G ε A i p l := by
  rcases hp.2 with ⟨j,rfl,_⟩|rfl
  · have hn : j ≠ l := by
      rintro rfl
      exact hr.cell hp.1 ht.batch hx
    rw [mixSet,ite_eq_right hn]
    exact ht.batch
  exact Finset.mem_filter.mpr ⟨ht.batch,hc.other ht hp.1.batch hu.symm⟩

theorem Link.new_row (hp : Link r c i p x u) (hE : Footprint r c y v E)
    (ha : allowed G ε r) (hb : allowed F ε c)
    (hr : Compliant G F ε r) (hc : Compliant F G ε c) (hs : Shape F ε B)
    (hx : G.Adj x y) (hu : F.Adj u v) (φ : ↥A.fixed ≃ ↥B.fixed) :
    payable G F ε A B φ C i p x (rowTrace i p x u ∪ E) := by
  right
  rcases hE.cases_row with ⟨k,t,ht,rfl⟩ | ⟨l,ht,rfl⟩
  · exact .inl ⟨k,t,ht.1.choose,hp.together ht hc hs hx.ne hu,
      y,ha k t y ht.1,hx,u,hp.target hb,v,ht.target hb,hu,rfl⟩
  exact .inr ⟨l,y,hp.mix ht hr hc hx hu,hx,u,hp.target hb,v,ht.inValue,hu,rfl⟩

theorem Footprint.new_row (hD : Footprint r c x u D) (hE : Footprint r c y v E)
    (ha : allowed G ε r) (hb : allowed F ε c)
    (hr : Compliant G F ε r) (hc : Compliant F G ε c) (hs : Shape F ε B)
    (hx : G.Adj x y) (hu : F.Adj u v) (φ : ↥A.fixed ≃ ↥B.fixed)
    {z : V} (hd : .inl (i,p,z) ∈ D ∪ E) :
    payable G F ε A B φ C i p z (D ∪ E) := by
  rcases Finset.mem_union.mp hd with hd | hd
  · obtain ⟨rfl,hp,rfl⟩ := hD.left hd
    exact hp.new_row hE ha hb hr hc hs hx hu φ
  obtain ⟨rfl,hp,rfl⟩ := hE.left hd
  rw [Finset.union_comm]
  exact hp.new_row hD ha hb hr hc hs hx.symm hu.symm φ

end Papers.Paper01.Table
