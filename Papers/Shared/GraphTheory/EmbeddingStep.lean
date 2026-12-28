module

public import Papers.Shared.GraphTheory.EmbeddingData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {x y z : V} {w v : W} {i : I} {R : Finset V} {C D : V → Finset W} {g : V → W}

variable {b : EmbeddingData H G I}


/-- An unoccupied candidate can be chosen so as to pay for the
    changes to all rows affected by the new vertex. -/
theorem EmbeddingState.choose (s : EmbeddingState b R C g) (hx : x ∈ b.X)
    (hs : b.τ*b.c ≤ ((C x \ R.image g).card:ℝ)) :
    ∃ v ∈ C x \ R.image g, ∀ y ∈ touched H b.X x,
      fee G (density G (b.U (b.f x)) (b.U (b.f y))) b.c (b.ordinary (b.f y)) C y v ≤
        b.ζ*(b.c:ℝ)^2 := by
  exact regular_choice (b.U (b.f x)) (fun y => b.U (b.f y)) (fun y => b.ordinary (b.f y))
    (touched H b.X x) (touched_small b.degree _ _) C
    (fun y hy => (b.assignment.adjacent x hx y (mem_touched.mp hy).1 (mem_touched.mp hy).2).2.1)
    (fun y hy => s.region y (mem_touched.mp hy).1) (b.part_size _)
    (fun _ _ => b.part_size _) (fun _ _ => b.row_size _)
    (Finset.sdiff_subset.trans (s.region x hx)) hs b.rates.size b.rates.free
    b.rates.regular b.rates.level b.rates.pick

theorem EmbeddingState.extend (s : EmbeddingState b R C g) (hx : x ∈ b.X) (hr : x ∉ R)
    (hs : b.τ*b.c ≤ ((C x \ R.image g).card:ℝ)) :
    ∃ D g', EmbeddingState b (insert x R) D g' := by
  obtain ⟨v,hv,he⟩ := s.choose hx hs
  obtain ⟨hc,hv⟩ := Finset.mem_sdiff.mp hv
  let g' := Function.update g x v
  have hnew : g' x = v := Function.update_self _ _ _
  have hold (y) (hy : y ∈ R) : g' y = g y :=
    Function.update_of_ne (fun h : y = x => hr (h ▸ hy)) _ _
  have hf (y) (hy : y ∈ R) : g' y ≠ g' x := by
    rw [hold _ hy,hnew]
    exact fun h => hv (Finset.mem_image.mpr ⟨y,hy,h⟩)
  let D (y : V) := if H.Adj x y then narrow G v (C y) else C y
  have hsub (y) : D y ⊆ C y := by
    unfold D
    split
    · exact Finset.filter_subset _ _
    exact Finset.Subset.refl _
  refine ⟨D,g',Finset.insert_subset hx s.sub,?_,?_,?_,?_,
    fun y hy => (hsub y).trans (s.region y hy),fun y hy => (hsub y).trans (s.allowed y hy),?_,?_,?_⟩
  · intro a ha z hz eq
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hz with rfl|hz'
    · rfl
    · exact ((hf z hz') eq.symm).elim
    · exact ((hf a ha') eq).elim
    rw [hold _ ha',hold _ hz'] at eq
    exact s.inj ha' hz' eq
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [hnew]
      exact s.region _ hx hc
    rw [hold _ hy]
    exact s.part _ hy
  · intro y hy hy'
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [hnew]
      exact s.allowed _ hy' hc
    rw [hold _ hy]
    exact s.lists _ hy hy'
  · intro a ha z hz e
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hz with rfl|hz'
    · exact (e.ne rfl).elim
    · rw [hnew,hold _ hz']
      exact s.links _ hx _ hc _ hz' e
    · rw [hnew,hold _ ha']
      exact (s.links _ hx _ hc _ ha' e.symm).symm
    rw [hold _ ha',hold _ hz']
    exact s.adj _ ha' _ hz' e
  · intro y hy w hw z hz h
    rcases Finset.mem_insert.mp hz with rfl|hz'
    · rw [hnew]
      simp only [D,ite_eq_left h.symm,narrow,Finset.mem_filter] at hw
      exact hw.2.symm
    rw [hold _ hz']
    exact s.links _ hy _ (hsub _ hw) _ hz' h
  · intro y hy
    rw [hits_inserted hr]
    by_cases h : H.Adj x y
    · simp only [D,ite_eq_left h]
      exact b.rates.next (touched_small b.degree R y) (b.assignment.adjacent x hx y hy h).2.2
        (s.width _ hy) (he _ (mem_touched.mpr ⟨hy,h⟩))
    simp only [D,ite_eq_right h,add_zero]
    exact s.width _ hy
  intro i
  refine (s.charge i).step (G := G) (X := b.X) hr (fun _ h => (b.member h).1) b.degree b.rates.visits
    ?_ (b.row_size _) (b.part_size _) (density_unit G (b.U (b.f x)) (b.U i))
    (v := v) ?_ ?_ ?_
  · intro z hz
    rw [← (b.member hz).2]
    exact s.region z (b.member hz).1
  · intro y hy
    exact ite_eq_left (mem_touched.mp hy).2
  · intro y hy hh
    exact ite_eq_right (fun h => hh (mem_touched.mpr ⟨hy,h⟩))
  intro y hy
  rw [← (b.member (Finset.mem_inter.mp hy).1).2]
  exact he _ (Finset.mem_inter.mp hy).2

end Papers.Shared.Regular
