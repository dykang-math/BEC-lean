module

public import Papers.Paper01.KimLiu.BoundaryLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Regular
variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {X S T : Finset V} {B : Finset W} {f : V → W} {x y : V} {w : W}
  {d n M J Z r t a k : ℕ} {γ p ε δ η ρ : ℝ}

omit [Fintype W] [DecidableRel G.Adj] in
theorem Placement.join (s : Placement H G S f) (hb : Disjoint (S.image f) B)
    (ht : T ⊆ Finset.univ \ S) {g : V → ↥B} (hg : Set.InjOn g T)
    (ha : ∀ x ∈ anchors H S, g x ∈ boundaryList H G S f B x)
    (he : ∀ x ∈ T, ∀ y ∈ T, (H.Adj x y → (G.induce (B : Set W)).Adj (g x) (g y))) :
    ∃ j, Placement H G (S ∪ T) j ∧ ∀ x ∈ S, j x = f x := by
  let j (x : V) := if x ∈ S then f x else (g x).val
  have hs (x) (hx : x ∈ S) : j x = f x := ite_eq_left hx
  have hn (x) (hx : x ∈ T) : j x = (g x).val := ite_eq_right (Finset.mem_sdiff.mp (ht hx)).2
  have hd (x) (hx : x ∈ S) (y) (hy : y ∈ T) : j x ≠ j y := by
    rw [hs x hx,hn y hy]
    exact fun eq => Finset.disjoint_left.mp hb (Finset.mem_image.mpr ⟨x,hx,eq⟩) (g y).property
  have hcross (x) (hx : x ∈ T) (y) (hy : y ∈ S) (e : H.Adj x y) : G.Adj (j x) (j y) := by
    have hm : x ∈ anchors H S := mem_anchors.mpr ⟨(Finset.mem_sdiff.mp (ht hx)).2,y,hy,e⟩
    rw [hs y hy,hn x hx]
    exact (mem_boundaryList.mp (ha x hm)) y hy e
  refine ⟨j,⟨?_,?_⟩,hs⟩
  · intro x hx y hy eq
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · rw [hs x hx,hs y hy] at eq
      exact s.inj hx hy eq
    · exact (hd _ hx _ hy eq).elim
    · exact (hd _ hy _ hx eq.symm).elim
    rw [hn x hx,hn y hy] at eq
    exact hg hx hy (Subtype.ext eq)
  intro x hx y hy e
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · rw [hs x hx,hs y hy]
    exact s.adj x hx y hy e
  · exact (hcross _ hy _ hx e.symm).symm
  · exact hcross _ hx _ hy e
  rw [hn x hx,hn y hy]
  exact he _ hx _ hy e

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem Placement.free_card (s : Placement H G S f) (hw : Fintype.card W = Fintype.card V) :
    (Finset.univ \ S.image f).card = Fintype.card V - S.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Finset.card_image_of_injOn s.inj,hw]

omit [Fintype W] in
theorem leftover_size (ha : 0 < a) (S T : Finset V) (hw : k ≤ Fintype.card V)
    (h : (((Finset.univ \ S) \ T).card:ℝ) ≤ (1/(a:ℝ))*k) :
    a*(Fintype.card V - (S ∪ T).card) ≤ Fintype.card V := by
  have he : (Finset.univ \ S) \ T = Finset.univ \ (S ∪ T) := by
    ext
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm] at h
  exact le_trans (by exact_mod_cast h : a * (Fintype.card V - (S ∪ T).card) ≤ k) hw

end Papers.Paper01.KimLiu
