module

public import Papers.Paper01.KimLiu.FlexibleGreedy
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The deletion profile is fixed before reserving Z. The deleted vertices
may be chosen after seeing Z. -/
def Deletions {W I : Type} [Fintype W] [Fintype I] (d t h : ℕ) (μ : ℝ)
    (G : SimpleGraph W) (c : W → Option I) : Prop :=
  ∀ (N : ℕ) (f : Option I → ℕ), (d+1)*N + ∑ i, f i = Fintype.card W →
    (↑(∑ i, f i) : ℝ) ≤ μ * Fintype.card W →
    (∀ i, quota t i = 1 →
      min ((Fintype.card W+1)/(d+1)) (cell c i).card ≤ N + f i) →
    ∃ Z : Finset W, Z.card + ∑ i, f i ≤ h ∧
      ∀ D : Finset W, Disjoint D Z → (∀ i, (D ∩ cell c i).card = f i) →
        Factor G (Finset.univ \ D) (d+1) N

/-- The finite host partition needed in the bounded maximum degree case. -/
def Partition {W : Type} [Fintype W] (d : ℕ) (μ : ℝ) (G : SimpleGraph W) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t h : ℕ) (c : W → Option I),
    1 ≤ t ∧ Fintype.card I + t = d+1 ∧ Room G c d t h ∧ Deletions d t h μ G c

def PartitionTheorem (d : ℕ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (W : Type) [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W) [DecidableRel G.Adj], Dense d n G → Partition d μ G

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I] {H : SimpleGraph V}
  {G : SimpleGraph W} {d t n N : ℕ} {c : W → Option I}

omit [Fintype I] in
theorem occupancy {l : V → Option I} {a : V → W} (ha : Function.Injective a)
    (he : ∀ x, c (a x) = l x) (i : Option I) :
    (Finset.univ.image a ∩ cell c i).card = (cell l i).card := by
  have hid : Finset.univ.image a ∩ cell c i = (cell l i).image a := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw,hc⟩ := Finset.mem_inter.mp hw
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨x,mem_cell.mpr ((he x).symm.trans (mem_cell.mp hc)),rfl⟩
    · intro hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
        mem_cell.mpr ((he x).trans (mem_cell.mp hx))⟩
  rw [hid,Finset.card_image_of_injective _ ha]

theorem Partition.embed [DecidableRel H.Adj] [Nonempty W] {μ : ℝ}
    (pg : Partition d μ G) (horder : Fintype.card V = Fintype.card W)
    (hd : H.maxDegree ≤ d) (hf : ((flex d H).card : ℝ) ≤ μ * Fintype.card W) :
    Contains G H := by
  obtain ⟨J,hJ,t,h,c,ht,hc,hg,hf'⟩ := pg
  have ho : Fintype.card ↥(flex d H) + (d+1)*(rigid d H).card = Fintype.card W := by
    rw [Fintype.card_coe,add_comm,split_order hd,horder]
  obtain ⟨l,hq,hp,hr⟩ := split_flexible ht hc ho (core_degree hd) c
  obtain ⟨Z,hz,hfac⟩ := hf' (rigid d H).card (fun i => (cell l i).card)
    (by rw [cell_sum,add_comm,ho]) (by rwa [cell_sum,Fintype.card_coe]) hq
  rw [cell_sum] at hz
  obtain ⟨a,ha,hout,hl,he⟩ := fill_region hg (core_degree hd) hp hr Z hz Finset.univ
  have hi : Function.Injective a := fun _ _ hh => ha (Finset.mem_univ _) (Finset.mem_univ _) hh
  refine restore_rigid hd a hi (fun x y => he x (Finset.mem_univ _) y (Finset.mem_univ _))
    (hfac _ ?_ (occupancy hi (fun x => hl x (Finset.mem_univ _))))
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact hout x hx

theorem few_of_partition (hp : PartitionTheorem d) : Few d := by
  obtain ⟨μ,hm,hu,n₀,hp⟩ := hp
  refine ⟨μ,hm,hu,max 1 n₀,?_⟩
  intro n hn V W _ _ hv hw H G _ _ hd hg hf
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  exact (hp n ((le_max_right _ _).trans hn) W hw G hg).embed (hv.trans hw.symm) hd
    (by rwa [hw])

theorem kimLiu13_of_partition_many (hp : ∀ d, 2 ≤ d → PartitionTheorem d)
    (hm : ∀ d, 2 ≤ d → Many d) : KimLiu13 :=
  kimLiu13_of_cases (fun _ hd => few_of_partition (hp _ hd)) hm

/-- The exact factor threshold, with no order hypothesis. -/
theorem exact_factor [DecidableRel G.Adj] (hd : 1 ≤ d)
    (hn : (d+1)*N = Fintype.card W)
    (hg : Dense d (Fintype.card W) G) :
    Factor G Finset.univ (d+1) N := by
  by_cases h₀ : N = 0
  · subst N
    exact ⟨∅,rfl,by simp,by simp⟩
  have hb : (Fintype.card W+1)/(d+1) ≤ N := by
    rw [← hn]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  have hdeg (y : W) : Gᶜ.degree y < N := by
    have := hg y
    have := SimpleGraph.degree_lt_card_verts (G := G) y
    rw [SimpleGraph.degree_compl]
    omega
  obtain ⟨f,hf⟩ := Equitable.exists_coloring_card_fiber_eq_of_forall_degree_lt
    N (by omega) (d+1) Gᶜ (by rw [mul_comm,hn]) hdeg
  let m := Equitable.fiber f
  have hi : Function.Injective m := by
    intro i j h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (m i).card by rw [show (m i).card = _ from hf i]; omega)
    exact ((Equitable.mem_fiber f i v).mp hv).symm.trans
      ((Equitable.mem_fiber f j v).mp (show v ∈ m j by rwa [← h]))
  refine ⟨Finset.univ.image m,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,
    Fintype.card_fin],?_,?_⟩
  · intro C hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨Finset.subset_univ _,G.isNClique_iff.mpr ⟨?_,hf i⟩⟩
    intro x hx y hy hne
    exact Classical.byContradiction fun h =>
      Equitable.isIndepSet_fiber f i hx hy hne ((G.compl_adj x y).mpr ⟨hne,h⟩)
  · intro C hc D hD hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hD
    exact Equitable.disjoint_fiber f (fun h => hne (congrArg m h))

theorem all_rigid [DecidableRel H.Adj] [DecidableRel G.Adj] (hd : 1 ≤ d)
    (horder : Fintype.card V = Fintype.card W)
    (hh : H.maxDegree ≤ d) (hf : flex d H = ∅) (hg : Dense d (Fintype.card W) G) :
    Contains G H := by
  have hc := split_order hh
  rw [hf,Finset.card_empty,add_zero,horder] at hc
  have : IsEmpty ↥(flex d H) := by rw [hf]; infer_instance
  refine restore_rigid hh (fun x => isEmptyElim x)
    (fun {x} => isEmptyElim x) (fun x => isEmptyElim x) ?_
  rw [Finset.eq_empty_of_isEmpty (Finset.univ : Finset ↥(flex d H)), Finset.image_empty,
    Finset.sdiff_empty]
  exact exact_factor hd hc hg

end Papers.Paper01.KimLiu
