module

public import Papers.Paper01.Bijections.OldPosition
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {φ : ↥A.fixed ≃ ↥B.fixed} {R : V → W → Prop}

theorem old_neighbors {X : Finset V} {Y : Finset W} {φ : ↥X ≃ ↥Y} {U : Finset W}
    {D : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (hf : ∀ y ∈ Y, into F y U ≤ D) :
    hits (blocked G F φ) x U ≤ into G x X * D := by
  let f := fun (u : W) (a : ↥X) => flag (G.Adj x a.val) * flag (F.Adj (φ a).val u)
  have hh (u : W) : flag (blocked G F φ x u) ≤ ∑ a, f u a := by
    have hn (a : ↥X) : 0 ≤ f u a := mul_nonneg (flag_nonneg _) (flag_nonneg _)
    by_cases he : blocked G F φ x u
    · rw [flag,ite_eq_left he]
      obtain ⟨a,hx,hu⟩ := he
      exact le_trans (show 1 ≤ f u a by simp [f,flag,hx.symm,hu])
        (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ _))
    rw [flag,ite_eq_right he]
    exact Finset.sum_nonneg fun a _ => hn a
  apply (Finset.sum_le_sum (s := U) (fun u _ => hh u)).trans
  rw [Finset.sum_comm,into_sum,← Finset.sum_coe_sort X,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  simp only [f,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (flag_nonneg _)
  simpa only [into_sum] using hf _ (φ a).property

omit [Fintype V] [Fintype W] [Fintype I] in
theorem hits_union (hd : Divided B) (R : V → W → Prop) (x : V) (S : Finset J) :
    ∑ j ∈ S, hits R x (B.part j) ≤ hits R x (Finset.univ.biUnion B.part) := by
  have hh : (↑S : Set J).PairwiseDisjoint B.part := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ hv hw => hne (hd.distinct hv hw)
  apply le_trans _ (hits_mono R x (Finset.biUnion_subset_biUnion_of_subset_left B.part
    (Finset.subset_univ S)))
  simp only [hits,Finset.sum_biUnion hh]
  exact le_rfl

omit [Fintype I] in
theorem FixedBounds.low (h : FixedBounds G F ε A B (blocked G F φ)) (he : Room ε T) (x) :
    hits (blocked G F φ) x (Finset.univ.biUnion B.part) ≤ ε^10 * width G * width F := by
  have hp := he.pos
  have hw := width_pos F
  exact (old_neighbors G x (φ := φ) h.fixed).trans
    ((mul_le_mul_of_nonneg_right ((into_le_degree G x _).trans (degree_lt_width G x).le)
      (by positivity)).trans_eq (by ring))

omit [Fintype J] in
theorem Lines.high (h : Lines F G ε T B A (Function.swap C)) (he : Room ε T)
    (hx : u ∈ B.values j) :
    hits (blocked F G φ.symm) u (Finset.univ.biUnion A.part) ≤ 4*ε*width F * width G := by
  have hs : B.fixed ⊆ (B.values j)ᶜ := fun _ hy => Finset.mem_compl.mpr fun hv =>
    Finset.disjoint_left.mp (h.divided.fixed_part j) hy (mem_values.mp hv).1
  have hh : into F u B.fixed ≤ 4*ε*width F :=
    (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) hs))).trans (h.away h.divided he hx)
  exact (old_neighbors F u (φ := φ.symm) (fun y _ =>
    (into_le_degree G y _).trans (degree_lt_width G y).le)).trans
    (mul_le_mul_of_nonneg_right hh (width_pos G).le)

omit [Fintype V] [Fintype W] in
theorem blocked_null (G : SimpleGraph V) (F : SimpleGraph W)
    {X : Finset V} {Y : Finset W} {φ : ↥X ≃ ↥Y} (he : ¬ X.Nonempty) :
    blocked G F φ = (fun _ _ => False) := by
  funext x u
  exact propext (iff_false_intro (fun ⟨a,_⟩ => he ⟨_,a.property⟩))

end Papers.Paper01.Table
