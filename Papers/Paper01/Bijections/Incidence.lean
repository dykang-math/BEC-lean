module

public import Papers.Paper01.Bijections.Observation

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

/-- Candidate observations at a resource. For a value we include every slot
of its component, even slots whose lists omit that value. -/
def tagIncidence (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :
    Sigma (Pos A B C) ⊕ Sigma (Val A B) → Finset (Tag V W I J)
  | .inl ⟨.inl i,p⟩ => (choices G ε A i p.val).image fun x => .inl (i,p.val,x)
  | .inl ⟨.inr j,t⟩ => (choices F ε B j t.val).image fun y => .inr (j,t.val,y)
  | .inr ⟨.inl i,x⟩ => (Slots B C i).image fun p => .inl (i,p,x.val)
  | .inr ⟨.inr j,y⟩ => (Slots A (Function.swap C) j).image fun t => .inr (j,t,y.val)

theorem tagIncidence_uses (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :
    Uses (L := lists G F ε A B C) observe (tagIncidence G F ε A B C) := by
  rintro σ ⟨i|j,p⟩
  · change ↥(Slots B C i) at p
    constructor
    · exact Finset.mem_image.mpr ⟨(left σ i p).val,
        sampled_left σ i p.val _ ⟨p.property,rfl⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩
  change ↥(Slots A (Function.swap C) j) at p
  constructor
  · exact Finset.mem_image.mpr ⟨(right σ j p).val,
      sampled_right σ j p.val _ ⟨p.property,rfl⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩

def cost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop) : Tag V W I J → ℝ
  | .inl (i,p,x) => totalCost G F ε A B φ C i p x
  | .inr (j,t,y) => totalCost F G ε B A φ.symm (Function.swap C) j t y

theorem Ready.incident_sum (h : Ready G F ε T A B φ C) (he : Room ε T)
    (a : Sigma (Pos A B C) ⊕ Sigma (Val A B)) :
    ∑ d ∈ tagIncidence G F ε A B C a, cost G F ε A B φ C d ≤ allowance ε := by
  obtain ⟨hl,hr⟩ := h.total_small he
  rcases a with ⟨i|j,p⟩|⟨i|j,x⟩
  · change ↥(Slots B C i) at p
    change ∑ d ∈ (choices G ε A i p.val).image (fun x => (.inl (i,p.val,x) : Tag V W I J)), cost G F ε A B φ C d ≤ allowance ε
    rw [Finset.sum_image (fun _ _ _ _ h => by simpa only [Sum.inl.injEq,
      Prod.mk.injEq,true_and] using h)]
    exact hl.position i p.val p.property
  · change ↥(Slots A (Function.swap C) j) at p
    change ∑ d ∈ (choices F ε B j p.val).image (fun y => (.inr (j,p.val,y) : Tag V W I J)), cost G F ε A B φ C d ≤ allowance ε
    rw [Finset.sum_image (fun _ _ _ _ h => by simpa only [Sum.inr.injEq,
      Prod.mk.injEq,true_and] using h)]
    exact hr.position j p.val p.property
  · change ↥(A.values i) at x
    change ∑ d ∈ (Slots B C i).image (fun z => (.inl (i,z,x.val) : Tag V W I J)), cost G F ε A B φ C d ≤ allowance ε
    rw [Finset.sum_image (fun _ _ _ _ h => by simpa only [Sum.inl.injEq,
      Prod.mk.injEq,true_and,and_true] using h)]
    exact hl.value i x.val x.property
  change ↥(B.values j) at x
  change ∑ d ∈ (Slots A (Function.swap C) j).image (fun t => (.inr (j,t,x.val) : Tag V W I J)), cost G F ε A B φ C d ≤ allowance ε
  rw [Finset.sum_image (fun _ _ _ _ h => by simpa only [Sum.inr.injEq,
    Prod.mk.injEq,true_and,and_true] using h)]
  exact hr.value j x.val x.property

theorem Ready.avoid (h : Ready G F ε T A B φ C) (he : Room ε T)
    (hw : Wide ε G) (hw' : Wide ε F) (hs : 8 * 16 * allowance ε ≤ 1 / 4)
    (Bad : Finset (Tag V W I J) → Prop)
    (hb : ∀ D, Bad D → D.Nonempty ∧ D.card ≤ 4)
    (hc : ∀ d, MassBound (ticket (charge G F ε A B)) (fun D => Bad D ∧ d ∈ D)
      (cost G F ε A B φ C d)) :
    ∃ σ : Sampled G F ε A B C, ∀ D, Bad D → ¬∀ d ∈ D, Occurs (left σ) (right σ) d := by
  obtain ⟨σ,hσ⟩ := (observation_encoding G F ε A B C).avoid_by_cost (h.margin he hw hw')
    _ (tagIncidence_uses G F ε A B C) Bad hb (by unfold allowance; positivity) hs (charge_nonneg G F ε A B) _
    hc (h.incident_sum he)
  exact ⟨σ,fun D hd hd' => hσ D hd ((recorded_iff σ D).mpr hd')⟩

end Papers.Paper01.Table
