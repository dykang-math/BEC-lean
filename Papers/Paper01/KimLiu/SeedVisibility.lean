module

public import Papers.Paper01.KimLiu.SeedLists

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

variable (s : SeedPartition H S A P Y X key d)
include s

theorem SeedPartition.group_bound (x : V) :
    (group H X x).card + (H.neighborFinset x ∩ Y).card ≤ H.degree x + 1 := by
  rw [group,Finset.card_insert_of_notMem (fun h =>
    H.notMem_neighborFinset_self x (Finset.mem_inter.mp h).1)]
  have hxy : Disjoint X Y := s.disjoint.2.mono_left Finset.subset_union_left
  have he : (H.neighborFinset x ∩ X).card + (H.neighborFinset x ∩ Y).card ≤ H.degree x := by
    rw [← Finset.card_union_of_disjoint (hxy.mono Finset.inter_subset_right
      Finset.inter_subset_right)]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  omega

theorem SeedPartition.pure (hx : x ∉ reach H S 2) (hy : y ∈ A ∪ Y)
    (he : H.Adj x y) : y ∈ Y := by
  rcases Finset.mem_union.mp hy with hy|hy
  · exact (hx (reach_adj (s.mem_a hy).1 he.symm)).elim
  exact hy

theorem SeedPartition.free_list (hx : x ∉ reach H S 2)
    (hn : ¬ (H.neighborFinset x ∩ Y).Nonempty) (R : SimpleGraph I) (f : V → I) :
    (fun σ => seedList H R A Y key f σ x) = fun _ => Finset.univ := by
  funext σ
  ext i
  rw [mem_seedList]
  refine iff_of_true (fun y hy e => (hn ⟨y,Finset.mem_inter.mpr
    ⟨(H.mem_neighborFinset _ _).mpr e,s.pure hx hy e⟩⟩).elim) (Finset.mem_univ _)

theorem SeedPartition.one_list (hx : x ∉ reach H S 2) (hy : y ∈ Y) (e : H.Adj x y)
    (R : SimpleGraph I) (f : V → I) :
    (fun σ => seedList H R A Y key f σ x) =
      fun σ => commonIn R {σ (key y)} Finset.univ := by
  funext σ
  ext i
  rw [mem_seedList]
  simp only [mem_commonIn,Finset.mem_univ,true_and,Finset.mem_singleton,forall_eq]
  constructor
  · intro h
    simpa [earlyColors,hy] using h y (Finset.mem_union_right _ hy) e
  intro h z hz e'
  have hz' := s.pure hx hz e'
  simpa only [earlyColors,hz',↓reduceIte,s.same hy hz' e e'] using h

theorem SeedPartition.tests [Nonempty I] (hd : H.maxDegree ≤ d)
    (hm : ∀ i T, miss R i T ≤ m) (f : V → I) :
    TestLists H X P (reach H S 2) (seedList H R A Y key f) d m := by
  refine ⟨s.centers_sub,Finset.disjoint_left.mpr fun x hx h =>
    s.centers.away x hx (reach_step h),fun x _ hx => ?_⟩
  have hg := s.group_bound x
  have hu := (H.degree_le_maxDegree x).trans hd
  by_cases h : (H.neighborFinset x ∩ Y).Nonempty
  · have h₁ := Finset.card_pos.mpr h
    obtain ⟨y,hy⟩ := h
    obtain ⟨he,hy⟩ := Finset.mem_inter.mp hy
    refine ⟨1,le_rfl,by omega,fun hp => ?_,?_⟩
    · have := s.gain x hp
      omega
    rw [s.one_list hx hy ((H.mem_neighborFinset _ _).mp he) R f]
    exact Visible.color hm _
  refine ⟨0,by decide,by omega,fun hp => ?_,?_⟩
  · have := s.gain x hp
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] at this
    omega
  rw [s.free_list hx h R f]
  exact Visible.full _ _

end Papers.Paper01.KimLiu
