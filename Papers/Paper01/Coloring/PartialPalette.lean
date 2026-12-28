module

public import Papers.Paper01.Coloring.RareEstimates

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


structure GoodClass (s K : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V)) (X : Finset V) : Prop where
  free : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y
  tests : ∀ Z ∈ T, ((X ∩ Z).card:ℝ) ≤ level s
  few : ((overfull s G X).card:ℝ) ≤ (s^8)⁻¹*K

def countAt (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset I) (C : I → Finset V) (v : V) :=
  (F.filter fun i => excess s G (C i) v).card

/-- Only indices in F have been assigned. K is the full palette parameter. -/
structure Batch (s K : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (n : I → ℕ)
    (T : Finset (Finset V)) (F : Finset I) (C : I → Finset V) : Prop where
  card : ∀ i ∈ F, (C i).card = n i
  unique : ∀ ⦃x i j⦄, i ∈ F → j ∈ F → x ∈ C i → x ∈ C j → i = j
  good : ∀ i ∈ F, GoodClass s K G T (C i)

structure Rare (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : SimpleGraph I)
    (n : I → ℕ) (T : Finset (Finset V)) (B : V → I → Prop)
    (F : Finset I) (C : I → Finset V) : Prop extends Batch s (Fintype.card I) G n T F C where
  allowed : ∀ i ∈ F, Permitted B C i i
  neighbors : ∀ i ∈ F, ∀ j ∈ F, Γ.Adj i j → Fits s G (C i) (C j)

def vacant (F : Finset I) (C : I → Finset V) := (F.biUnion C)ᶜ

def marked (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (F : Finset I)
    (C : I → Finset V) (i : I) := (Γ.neighborFinset i ∩ F).biUnion C

def candidates (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : SimpleGraph I)
    [DecidableRel Γ.Adj] (B : V → I → Prop) (F : Finset I) (C : I → Finset V)
    (i : I) := (F.biUnion C ∪ col B i ∪ marked Γ F (fun j => overfull s G (C j)) i)ᶜ

omit [Fintype I] in
theorem Batch.volume (h : Batch s K G n T F C) :
    (F.biUnion C).card = ∑ i ∈ F, n i := by
  rw [Finset.card_biUnion (fun i hi j hj hne => Finset.disjoint_left.mpr
    (fun _ hx hy => hne (h.unique hi hj hx hy)))]
  exact Finset.sum_congr rfl h.card

omit [Fintype I] in
theorem Batch.append (h : Batch s K G n T F C) (hi : i ∉ F)
    (hx : X.card = n i) (hg : GoodClass s K G T X)
    (hw : X ⊆ vacant F C) :
    Batch s K G n T (insert i F) (Function.update C i X) := by
  have he (j) (hj : j ∈ F) : (Function.update C i X) j = C j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have hd {j} (hj : j ∈ F) {x} (hx : x ∈ X) (hy : x ∈ C j) : False :=
    Finset.mem_compl.mp (hw hx) (Finset.mem_biUnion.mpr ⟨j,hj,hy⟩)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rwa [Function.update_self]
    rw [he _ hj,h.card _ hj]
  · intro x j k hj hk ha hb
    rcases Finset.mem_insert.mp hj with hji|hj'
    · subst j
      rw [Function.update_self] at ha
      rcases Finset.mem_insert.mp hk with hki|hk'
      · exact hki.symm
      rw [he _ hk'] at hb
      exact (hd hk' ha hb).elim
    rw [he _ hj'] at ha
    rcases Finset.mem_insert.mp hk with hki|hk'
    · subst k
      rw [Function.update_self] at hb
      exact (hd hj' hb ha).elim
    rw [he _ hk'] at hb
    exact h.unique hj' hk' ha hb
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rwa [Function.update_self]
  rw [he _ hj]
  exact h.good _ hj

omit [Fintype I] in
theorem tally_append {A : Finset V} (hi : i ∉ F)
    (ha : overfull s G X ⊆ A) (hu : ∀ x, countAt s G F C x ≤ u x) (x : V) :
    countAt s G (insert i F) (Function.update C i X) x ≤ tally u A x := by
  let S := F.filter fun j => excess s G (C j) x
  let D := (insert i F).filter fun j => excess s G (Function.update C i X j) x
  have hd {j} (h : j ∈ D) : (j = i ∧ x ∈ A) ∨ j ∈ S := by
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_insert.mp hj with rfl|hm
    · rw [Function.update_self] at hx
      exact Or.inl ⟨rfl,ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)⟩
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)] at hx
    exact Or.inr (Finset.mem_filter.mpr ⟨hm,hx⟩)
  change D.card ≤ _
  by_cases hx : x ∈ A
  · have hh : D ⊆ insert i S :=
      fun j hj => Finset.mem_insert.mpr ((hd hj).imp_left And.left)
    simp only [tally,hx,↓reduceIte]
    exact (Finset.card_le_card hh).trans ((Finset.card_insert_le ..).trans
      (Nat.add_le_add_right (hu x) _))
  have hh : D ⊆ S := fun _ hj => (hd hj).resolve_left (fun ha => hx ha.2)
  simpa only [tally,hx,↓reduceIte] using (Finset.card_le_card hh).trans (hu x)

end Papers.Paper01.Coloring
