module

public import Papers.Paper01.Bijections.TableBounds

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ} {f : Frame G ε} {b : J → Finset f.Node} {X : Finset V}
  {i : ↥f.Z} {j : J} {u v : f.Node} {x y : V}

omit [Fintype J] in
theorem Painted.marked (h : Painted f b X)
    (hh : (markedSet G ε (chart f b X) i j).Nonempty) :
    ∃ u ∈ b j, markedSet G ε (chart f b X) i j ⊆ u.val := by
  obtain ⟨x,hx⟩ := hh
  obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hx
  obtain ⟨u,hu,hx⟩ := Frame.mem_lift.mp hs
  refine ⟨u,hu,?_⟩
  intro y hy
  obtain ⟨hs',hm'⟩ := Finset.mem_filter.mp hy
  obtain ⟨v,hv,hy⟩ := Frame.mem_lift.mp hs'
  have he := Frame.heavy_unique (h.proper j) hu hv i.property ⟨x,hx,hm⟩ ⟨y,hy,hm'⟩
  exact he.symm ▸ hy

theorem Painted.shape (h : Painted f b X) (hf : Candidates f γ a) (hs : Scale ε γ) :
    Shape G ε (chart f b X) := by
  have hw := (width_pos G).le
  refine ⟨fun i => (hf.size _ i.property).trans (mul_le_mul_of_nonneg_right hf.small hw),
    fun i => (hf.cut _ i.property).trans (mul_le_mul_of_nonneg_right hf.small (sq_nonneg _)),
    fun i => ?_,fun i _ hx => hs.internal (hf.centers.low i.property) hx,
    fun i _ hx => hs.external (hf.centers.low i.property) hx,
    fun j => hf.lift_independent (h.proper j),fun i j => ?_,fun i j he => ?_⟩
  · rw [h.sent hf hs]
    exact (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
      (hf.image_cluster hs i.property))).trans ((hf.count _ i.property).trans
        (mul_le_mul_of_nonneg_right hf.small hw))
  · rcases (markedSet G ε (chart f b X) i j).eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨u,_,hu⟩ := h.marked he
    exact (Finset.card_le_card hu).trans (Frame.card_le u)
  obtain ⟨u,_,hu⟩ := h.marked (i := i) (j := j) (Finset.card_pos.mp (by rw [he]; decide))
  rcases Frame.cases u with ⟨x,_,he'⟩|⟨z,hz,e,he',hv⟩
  · have hh := Finset.card_le_card hu
    rw [he,he',Finset.card_singleton] at hh
    omega
  rw [hv] at hu
  exact ⟨⟨z,hz⟩,hu.trans (hf.inside hz he')⟩


omit [Fintype J] in
theorem occupied_marked (hf : Candidates f γ a) (hs : Scale ε γ)
    (ho : (chart f b X).occupied i j) : (markedSet G ε (chart f b X) i j).Nonempty := by
  obtain ⟨x,hx⟩ := ho
  obtain ⟨hc,ht⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_filter.mpr ⟨ht,hs.heavy_inside (hf.centers.low i.property) hc⟩⟩

end Papers.Paper01.Table
