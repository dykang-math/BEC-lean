module

public import Papers.Paper01.KimLiu.ScatteredCenters

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

/-- A set of independent preassigned vertices. Each occupied pair is
    given the common random color of its center. -/
structure Seeds (H : SimpleGraph V) [DecidableRel H.Adj] (S P Y : Finset V)
    (key : V → V) (d : ℕ) : Prop where
  centers : Scattered H S P d
  size : Y.card ≤ P.card*2
  node : ∀ y ∈ Y, key y ∈ P ∧ H.Adj (key y) y
  indep : ∀ y ∈ Y, ∀ z ∈ Y, ¬ H.Adj y z
  gain : ∀ x ∈ P, H.degree x < d ∨ 2 ≤ (H.neighborFinset x ∩ Y).card

theorem Scattered.seeds (s : Scattered H S P d) (hd : H.maxDegree ≤ d) :
    ∃ Y key, Seeds H S P Y key d := by
  have hp (x) : ∃ U : Finset V, x ∈ P → U.card ≤ 2 ∧ (∀ y ∈ U, H.Adj x y) ∧
      (∀ y ∈ U, ∀ z ∈ U, ¬ H.Adj y z) ∧ (H.degree x < d ∨ 2 ≤ U.card) := by
    by_cases h : x ∈ P
    · obtain ⟨W,hw⟩ := center_pair hd (s.flex h)
      exact ⟨W,fun _ => hw⟩
    exact ⟨∅,fun hc => (h hc).elim⟩
  choose U hu using hp
  let Y := P.biUnion U
  have hk (y) : ∃ x, y ∈ Y → x ∈ P ∧ y ∈ U x := by
    by_cases h : y ∈ Y
    · obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp h
      exact ⟨x,fun _ => ⟨hx,hy⟩⟩
    exact ⟨y,fun h' => (h h').elim⟩
  choose key hkey using hk
  have hl (y) (hy : y ∈ Y) := (hu (key y) (hkey y hy).1).2.1 y (hkey y hy).2
  refine ⟨Y,key,s,?_,fun y hy => ⟨(hkey y hy).1,hl y hy⟩,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    simpa only [Finset.sum_const,smul_eq_mul] using
      Finset.sum_le_sum (s := P) (fun x hx => (hu x hx).1)
  · intro y hy z hz e
    have he : key z = key y := s.unique (hkey y hy).1 (hkey z hz).1
      (pair_link (hl y hy) e) (reach_step (one_link (hl z hz)))
    exact (hu (key y) (hkey y hy).1).2.2.1 _ (hkey y hy).2 _
      (he ▸ (hkey z hz).2) e
  intro x hx
  apply (hu x hx).2.2.2.imp_right
  refine fun h => h.trans (Finset.card_le_card ?_)
  intro y hy
  exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ((hu x hx).2.1 y hy),
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩⟩

theorem Seeds.near (s : Seeds H S P Y key d) (hy : y ∈ Y) :
    key y ∈ reach H {y} 1 := one_link (s.node y hy).2.symm

theorem Seeds.same (s : Seeds H S P Y key d) (hy : y ∈ Y) (hz : z ∈ Y)
    (e : H.Adj x y) (e' : H.Adj x z) : key z = key y :=
  s.centers.unique (s.node y hy).1 (s.node z hz).1
    (pair_link (s.node y hy).2 e.symm) (pair_link (s.node z hz).2 e'.symm)

theorem Seeds.far (s : Seeds H S P Y key d) (hy : y ∈ Y) : y ∉ reach H S 2 :=
  fun h => s.centers.away _ (s.node y hy).1 (reach_adj h (s.node y hy).2.symm)

theorem Seeds.outside (s : Seeds H S P Y key d) (hx : x ∈ P) : x ∉ Y := by
  intro h
  have hc := s.centers.unique hx (s.node x h).1
    (reach_step (reach_step (r := 0) (Finset.mem_singleton_self _)))
    (reach_step (one_link (s.node x h).2))
  exact (s.node x h).2.ne hc

end Papers.Paper01.KimLiu
