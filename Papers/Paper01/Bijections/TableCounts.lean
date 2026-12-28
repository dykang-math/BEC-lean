module

public import Papers.Paper01.Bijections.ColoredTable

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
theorem Painted.cell_count (h : Painted f b X) (hf : Candidates f γ a) (hs : Scale ε γ)
    (i : ↥f.Z) (j) :
    (f.image (cluster G ε i.val) ∩ b j).card =
      if (chart f b X).occupied i j then 1 else 0 := by
  by_cases ht : (chart f b X).occupied i j
  · obtain ⟨x,hx⟩ := ht
    have hc := (Finset.mem_inter.mp hx).1
    obtain ⟨u,hu,hm⟩ := Frame.mem_lift.mp (Finset.mem_inter.mp hx).2
    have he : u ∈ f.image (cluster G ε i.val) := Frame.mem_image.mpr ⟨x,hm,hc⟩
    have hh : f.image (cluster G ε i.val) ∩ b j = {u} := by
      ext v
      rw [Finset.mem_singleton,Finset.mem_inter]
      exact ⟨fun hv => h.classes hf hs hv.2 hu hv.1 he,
        fun hv => hv.symm ▸ And.intro he hu⟩
    rw [hh,Finset.card_singleton,ite_eq_left (show (chart f b X).occupied i j from ⟨x,hx⟩)]
  rw [ite_eq_right ht,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨he,hj⟩ := Finset.mem_inter.mp hu
  obtain ⟨x,hx,hm⟩ := Frame.mem_image.mp he
  exact ht ⟨x,Finset.mem_inter.mpr ⟨hm,Frame.mem_lift.mpr ⟨u,hj,hx⟩⟩⟩

theorem Painted.sent (h : Painted f b X) (hf : Candidates f γ a) (hs : Scale ε γ)
    (i : ↥f.Z) : ((chart f b X).sent i).card = (chosen f b i).card := by
  rw [chosen,Finset.inter_biUnion,Finset.card_biUnion,Side.sent,line,Finset.card_filter]
  · exact Finset.sum_congr rfl fun j _ => (h.cell_count hf hs i j).symm
  intro j _ l _ hne
  exact Finset.disjoint_left.mpr fun _ hu hv => hne (h.unique
    (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2)

theorem unit_count (hf : Candidates f γ a) (hs : Scale ε γ) (u : f.Node) :
    u.val.card = 1 + ∑ i : ↥f.Z, if u ∈ f.image (cluster G ε i.val) then 1 else 0 := by
  rcases Frame.cases u with ⟨x,hx,he⟩|⟨z,hz,e,he,hu⟩
  · have hh (i : ↥f.Z) : u ∉ f.image (cluster G ε i.val) := by
      intro hm
      obtain ⟨y,hy,hc⟩ := Frame.mem_image.mp hm
      rw [he,Finset.mem_singleton] at hy
      exact mem_outside.mp hx _ i.property (hy ▸ hc)
    simp [hh,he]
  let i : ↥f.Z := ⟨z,hz⟩
  have ha : u ∈ f.image (cluster G ε i.val) :=
    Frame.mem_image.mpr ⟨e.1,by simp [hu,ends],(hf.matching z hz).inside e he |>.1⟩
  rw [(pair_in_part hf hs ha).2,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),ite_eq_left ha]
  intro t _ hn
  refine ite_eq_right ?_
  intro ht
  obtain ⟨x,hx,hc⟩ := Frame.mem_image.mp ht
  exact hn (Subtype.ext (hf.centers.separate hs t.property i.property hc
    ((pair_in_part hf hs ha).1 hx)))

omit [Fintype J] in
theorem Painted.batch_size (h : Painted f b X) (hf : Candidates f γ a) (hs : Scale ε γ)
    (j : J) : (f.lift (b j)).card = (b j).card + ((chart f b X).received j).card := by
  rw [Frame.lift,Finset.card_biUnion]
  · simp only [unit_count hf hs,Finset.sum_add_distrib]
    rw [Finset.sum_comm,Finset.card_eq_sum_ones (b j),Side.received,line,Finset.card_filter]
    refine congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => ?_))
    have hh : f.image (cluster G ε i.val) ∩ b j =
        (b j).filter fun u => u ∈ f.image (cluster G ε i.val) := by ext; simp [and_comm]
    have hc := h.cell_count hf hs i j
    rw [hh,Finset.card_filter] at hc
    exact hc
  exact fun u _ v _ hne => Finset.disjoint_left.mpr fun _ hx hy => hne (hf.unique hs hx hy)

end Papers.Paper01.Table
