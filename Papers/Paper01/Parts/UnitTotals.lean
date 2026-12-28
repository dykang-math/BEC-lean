module

public import Papers.Paper01.Parts.Shortfalls

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε} {Z : Finset V} {z x : V}

theorem Candidates.ends_inj (h : Candidates f γ a) (hz : z ∈ f.Z) :
    Set.InjOn ends (f.M z : Set (V × V)) := by
  intro i hi j hj he
  by_contra hn
  have hx : i.1 ∈ ends i := by simp [ends]
  exact Finset.disjoint_left.mp ((h.matching z hz).unique hi hj hn) hx (he ▸ hx)

theorem Candidates.image_cluster_eq (h : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) : (f.image (cluster G ε z)).card = (f.M z).card := by
  apply le_antisymm (h.image_cluster s hz)
  rw [← Fintype.card_coe,← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun e : ↥(f.M z) => f.pair z hz e.val e.property)
  · intro i _
    exact Frame.mem_image.mpr ⟨i.val.1,by change i.val.1 ∈ ends i.val; simp [ends],
      ((h.matching z hz).inside _ i.property).1⟩
  intro i _ j _ he
  exact Subtype.ext (h.ends_inj hz i.property j.property (congrArg Subtype.val he))

theorem Candidates.cluster_total (h : Candidates f γ a) (s : Scale ε γ) :
    f.free.card + ∑ z ∈ f.Z, (cluster G ε z).card = Fintype.card V := by
  have hd : (f.Z : Set V).PairwiseDisjoint (cluster G ε) := (h.centers.decomposition s).disjoint
  rw [← Finset.card_biUnion hd]
  exact Finset.card_compl_add_card _

theorem Candidates.node_total (h : Candidates f γ a) (s : Scale ε γ) :
    Fintype.card f.Node = f.free.card + ∑ z ∈ f.Z, (f.M z).card := by
  have hd : Disjoint (f.free.image (fun x => ({x} : Finset V)))
      (f.Z.biUnion (fun z => (f.M z).image ends)) := by
    apply Finset.disjoint_left.mpr
    intro U hu hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z,hz,hm⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    exact mem_outside.mp hx _ hz (h.inside hz hi (by rw [he]; simp))
  have ht : (f.Z : Set V).PairwiseDisjoint (fun z => (f.M z).image ends) := by
    intro z hz y hy hn
    apply Finset.disjoint_left.mpr
    intro U hu hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hv
    have hx : i.1 ∈ ends i := by simp [ends]
    exact hn (h.centers.separate s hz hy (h.inside hz hi hx)
      (h.inside hy hj (he.symm ▸ hx)))
  have hi : Function.Injective (fun x => ({x} : Finset V)) :=
    fun x y he => by simpa only [Finset.singleton_inj] using he
  change Fintype.card ↥f.units = _
  rw [Fintype.card_coe,Frame.units,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hi,Finset.card_biUnion ht]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ hz =>
    Finset.card_image_of_injOn (h.ends_inj hz)))

theorem Candidates.nodes_le (h : Candidates f γ a) (s : Scale ε γ) :
    Fintype.card f.Node ≤ Fintype.card V := by
  rw [h.node_total s,← h.cluster_total s]
  refine Nat.add_le_add_left ?_ _
  refine Finset.sum_le_sum fun z hz => ?_
  have hp := h.matching z hz
  have ht := Finset.card_le_card hp.used_sub
  rw [hp.used_card] at ht
  omega

/-- Counting a pair once removes one seat from the part. -/
theorem Candidates.total_shortfall (h : Candidates f γ a) (s : Scale ε γ) (hf : f.fits) :
    Fintype.card ↥f.Z * D G = Fintype.card V - Fintype.card f.Node +
      ∑ i, f.shortfall i := by
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hf.eq i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Finset.sum_coe_sort f.Z (fun z => (cluster G ε z).card),
    Finset.sum_coe_sort f.Z (fun z => (f.M z).card)] at ht
  have ha := h.cluster_total s
  have hb := h.node_total s
  have hc := h.nodes_le s
  omega

end Papers.Paper01.Parts
