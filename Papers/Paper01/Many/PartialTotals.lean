module

public import Papers.Paper01.ColumnProof
public import Papers.Paper01.Bijections.TableInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

variable {J : Type*} [Fintype J] {c : J → Finset f.Node} {x : V} {u : f.Node}

theorem singleton_of_free (hf : Candidates f γ a) (h : Scale ε γ)
    (hx : x ∈ f.free) (hu : x ∈ u.val) : u.val = {x} :=
  congrArg Subtype.val (hf.unique h hu
    (show x ∈ (f.single x hx).val from Finset.mem_singleton_self x))

theorem image_free_card (hf : Candidates f γ a) (h : Scale ε γ)
    (hx : X ⊆ f.free) : (f.image X).card = X.card := by
  rw [← Fintype.card_coe X,← Finset.card_univ]
  symm
  refine Finset.card_bij (fun y _ => f.single y.val (hx y.property))
    (fun y _ => Frame.mem_image.mpr ⟨y.val,Finset.mem_singleton_self _,y.property⟩) ?_ ?_
  · intro y _ z _ hy
    have he : ({y.val} : Finset V) = {z.val} := congrArg Subtype.val hy
    exact Subtype.ext (Finset.singleton_inj.mp he)
  intro v hv
  obtain ⟨x,hu,hX⟩ := Frame.mem_image.mp hv
  exact ⟨⟨x,hX⟩,Finset.mem_univ _,hf.unique h (Finset.mem_singleton_self _) hu⟩

theorem painted_split (hf : Candidates f γ a) (h : Scale ε γ) (p : Painted f c X) :
    Finset.univ.biUnion c = f.image (f.free \ X) ∪
      Finset.univ.biUnion (chosen f c) := by
  ext u
  constructor
  · intro hu
    rcases Frame.cases u with ⟨x,hx,he⟩|⟨z,hz,i,hi,he⟩
    · have hm : x ∈ u.val := he.symm ▸ Finset.mem_singleton_self x
      apply Finset.mem_union_left _ (Frame.mem_image.mpr ⟨x,hm,Finset.mem_sdiff.mpr ⟨hx,?_⟩⟩)
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hu
      exact fun hh => Finset.disjoint_left.mp (p.reserved j) hh
        (Frame.mem_lift.mpr ⟨u,hj,hm⟩)
    have hm : u ∈ f.image (cluster G ε z) :=
      Frame.mem_image.mpr ⟨i.1,by simp [ends,he],((hf.matching z hz).inside i hi).1⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨⟨z,hz⟩,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hm,hu⟩⟩)
  intro hu
  rcases Finset.mem_union.mp hu with hu|hu
  · obtain ⟨x,hx,hm⟩ := Frame.mem_image.mp hu
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨j,hj⟩ := p.all _ hy hn
    obtain ⟨v,hv,he⟩ := Frame.mem_lift.mp hj
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hf.unique h he hx ▸ hv⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
  exact (Finset.mem_inter.mp hi).2

theorem painted_count (hf : Candidates f γ a) (h : Scale ε γ) (p : Painted f c X) :
    (∑ j, (c j).card) + X.card = f.free.card + ∑ i, (chosen f c i).card := by
  have hc : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint c :=
    fun _ _ _ _ hn => Finset.disjoint_left.mpr fun _ ha hb => hn (p.unique ha hb)
  have hd : (↑(Finset.univ : Finset ↥f.Z) : Set ↥f.Z).PairwiseDisjoint (chosen f c) := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x,hx,he⟩ := Frame.mem_image.mp (Finset.mem_inter.mp hi).1
    exact hn (Subtype.ext (hf.centers.separate h i.property j.property he
      ((pair_in_part hf h (Finset.mem_inter.mp hj).1).1 hx)))
  have he : Disjoint (f.image (f.free \ X)) (Finset.univ.biUnion (chosen f c)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨x,hx,hm⟩ := Frame.mem_image.mp hv
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
    exact mem_outside.mp (Finset.mem_sdiff.mp hm).1 i.val i.property
      ((pair_in_part hf h (Finset.mem_inter.mp hi).1).1 hx)
  rw [← Finset.card_biUnion hc,painted_split hf h p,Finset.card_union_of_disjoint he,
    Finset.card_biUnion hd,image_free_card hf h Finset.sdiff_subset,
    Finset.card_sdiff_of_subset p.outside]
  have hu := Finset.card_le_card p.outside
  omega

end Papers.Paper01.Many
