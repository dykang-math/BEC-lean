module

public import Papers.Paper01.Bijections.Payable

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

/-- A short set of observations with a cost witness at every observation.
This overfamily can be avoided even before proving that every actual
conflict gives such a witness. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop) (D : Finset (Tag V W I J)) : Prop where
  nonempty : D.Nonempty
  length : D.card ≤ 4
  rows : ∀ i p x, .inl (i,p,x) ∈ D → payable G F ε A B φ C i p x D
  cols : ∀ j t u, .inl (j,t,u) ∈ reverseTags D →
    payable F G ε B A φ.symm (Function.swap C) j t u (reverseTags D)

theorem Certificate.swap (h : Certificate G F ε A B φ C D) :
    Certificate F G ε B A φ.symm (Function.swap C) (reverseTags D) := by
  refine ⟨h.nonempty.image _,Finset.card_image_le.trans h.length,h.cols,?_⟩
  rw [reverse_twice]
  exact h.rows

theorem certificate_cost (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop) (d) :
    MassBound (ticket (charge G F ε A B))
      (fun D => Certificate G F ε A B φ C D ∧ d ∈ D) (cost G F ε A B φ C d) := by
  rcases d with ⟨i,p,x⟩ | ⟨j,t,u⟩
  · exact (cover_payable G F ε A B φ C i p x).sub (fun _ hd => hd.1.rows i p x hd.2)
  refine (cover_payable F G ε B A φ.symm (Function.swap C) j t u).pull
    reverseTags reverse_injective ?_ (fun D _ => reverse_ticket G F ε A B D)
  exact fun D hd => hd.1.cols j t u (Finset.mem_image.mpr ⟨_,hd.2,rfl⟩)

def Avoids (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (φ : ↥A.fixed ≃ ↥B.fixed)
    (r : Fill A B C) (c : Fill B A (Function.swap C)) :=
  ∀ D, Certificate G F ε A B φ C D → ¬ ∀ d ∈ D, Occurs r c d

theorem Avoids.swap (h : Avoids G F ε φ r c) : Avoids F G ε φ.symm c r := by
  intro D hD ho
  apply h (reverseTags D) hD.swap
  intro d hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
  rcases a with ⟨j,t,u⟩|⟨i,p,x⟩ <;> exact ho _ ha

theorem Ready.avoid_certificates (h : Ready G F ε T A B φ C) (he : Room ε T)
    (hw : Wide ε G) (hw' : Wide ε F) (hs : 8 * 16 * allowance ε ≤ 1 / 4) :
    ∃ σ : Sampled G F ε A B C, Avoids G F ε φ (left σ) (right σ) :=
  h.avoid he hw hw' hs _ (fun _ hD => ⟨hD.nonempty,hD.length⟩)
    (certificate_cost G F ε A B φ C)

theorem Avoids.compliant (h : Avoids G F ε φ r c) (hr : allowed G ε r) :
    Compliant G F ε r := by
  apply hr.comply
  intro i p x hp hv
  apply h {.inl (i,p,x)} ?_
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    exact hp
  refine ⟨Finset.singleton_nonempty _,by simp,?_,?_⟩
  · intro k t y hd
    simp only [Finset.mem_singleton,Sum.inl.injEq,Prod.mk.injEq] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact .inl (.inl ⟨hv,rfl⟩)
  simp [reverseTags]

end Papers.Paper01.Table
