module

public import Papers.Paper01.Parts.ConsecutiveBound
public import Papers.Paper01.Coloring.PaletteProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
open Papers.Shared.Batches Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a L ν : ℝ} {f : Frame G ε} {z x : V} {S U : Finset V}
  {T : V → Finset (Finset V)} {I : Finset f.Node}

open Table

theorem Ordered.light_test (h : Ordered f T) (hf : Candidates f γ a)
    (s : Scale ε γ) (he : Room ε L) (hz : z ∈ f.Z)
    (hs : S ⊆ f.lift I) (hl : ∀ x ∈ S, into G x (cluster G ε z) ≤ ε^15 * width G)
    (ht : ∀ U ∈ f.localTests T z, ((I ∩ U).card:ℝ) ≤ L) :
    arcs G S (cluster G ε z) ≤ ε^13 * width G := by
  apply h.light_sum hf he hz _ hl
  · intro U hU
    have hb : ((I ∩ f.image U).card:ℝ) ≤ L := by
      by_cases hu : f.image U = ∅
      · simp only [hu,Finset.inter_empty,Finset.card_empty,Nat.cast_zero]
        exact zero_le_one.trans he.test
      exact ht _ (Finset.mem_erase.mpr ⟨hu,Finset.mem_image_of_mem _ hU⟩)
    have hc := (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl U) hs)).trans
      (f.lift_inter_card U I)
    rw [Finset.inter_comm (f.image U)] at hc
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  intro x hx
  exact Finset.mem_compl.mpr fun hc =>
    (not_lt_of_ge (hl x hx)) (s.heavy_inside (hf.centers.low hz) hc)

variable {W : Type*} [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj]
  {g : Frame F ε} {b : ↥g.Z → Finset f.Node} {X : Finset V}

/-- Only these two tests are needed from a coloring, even a partial one. -/
structure ClassTests (f : Frame G ε) (g : Frame F ε) (T : V → Finset (Finset V))
    (L : ℝ) (b : ↥g.Z → Finset f.Node) : Prop where
  test : ∀ i, ∀ U ∈ f.tests T, ((b i ∩ U).card:ℝ) ≤ L
  adjacent : ∀ i j, g.links.Adj i j → ∀ u ∈ b i,
    ((b j ∩ f.graph.neighborFinset u).card:ℝ) ≤ L

theorem ClassTests.light (p : ClassTests f g T L b) (h : Ordered f T)
    (hf : Candidates f γ a) (s : Scale ε γ) (he : Room ε L)
    (X : Finset V) (i : ↥f.Z) (j : ↥g.Z) :
    arcs G (lights G ε (chart f b X) i j) ((chart f b X).part i) ≤ ε^13 * width G := by
  exact h.light_test (I := b j) hf s he i.property (Finset.filter_subset ..)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun U hu => p.test j U (Finset.mem_biUnion.mpr ⟨i.val,i.property,hu⟩))

theorem ClassTests.across (p : ClassTests f g T L b) (hf : Candidates f γ a)
    (i j : ↥g.Z) (hij : g.links.Adj i j) (x : V) (hx : x ∈ f.lift (b i)) :
    into G x (f.lift (b j)) ≤ 2*L := by
  obtain ⟨u,hu,he⟩ := Frame.mem_lift.mp hx
  have hb := hf.lift_neighbors he (b j)
  rw [Finset.inter_comm (f.graph.neighborFinset u)] at hb
  apply (Nat.cast_le.mpr hb).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (p.adjacent i j hij u hu) (by norm_num)

variable {T' : W → Finset (Finset W)} {d : ↥f.Z → Finset g.Node} {γ' a' : ℝ}

theorem ClassTests.limits (p : ClassTests f g T L b) (q : ClassTests g f T' L d)
    (h : Ordered f T) (hf : Candidates f γ a) (s : Scale ε γ)
    (hg : Candidates g γ' a') (he : Room ε L)
    (X : Finset V) (Y : Finset W) :
    Limits G F ε L (chart f b X) (chart g d Y) := by
  refine ⟨fun i j => (p.light h hf s he X i j).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one he.pos.le he.one (by decide : 3 ≤ 13)) (width_pos G).le
  exact fun i j hij ht y hy => q.across hg i j ⟨hij,ht⟩ y hy

theorem ClassTests.of_solution {s : ℝ} {n : ↥g.Z → ℕ} {B : f.Node → ↥g.Z → Prop}
    (q : Coloring.Solution s f.graph g.links n (f.tests T) B b) :
    ClassTests f g T (Coloring.level s) b where
  test i U hu := by
    convert q.tests i U hu using 3
    ext x
    simp
  adjacent i j hij u hu := by
    convert q.nearby j i hij.symm u hu using 3
    ext x
    simp

end Papers.Paper01.Parts
