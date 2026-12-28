module

public import Papers.Paper01.SparseBlockBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P V I : Type*} [Fintype P] [Fintype V] [Fintype I] {q N : ℝ}
  {A S : Finset P} {Z : Finset V}

theorem sparse_tail {D : I → Finset P} {f : I → (P ≃ V) → ℝ}
    (hq : 0 < q) (hu : q ≤ 1 / 1024) (hf : LocalTerms 2 D f)
    (hb : MeanBound (3 * momentOrder (q ^ 2)) (total f) (8192 * (q ^ 8)⁻¹))
    (τ : P ≃ V) (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {σ | total f σ > (q ^ 10)⁻¹} ≤ rate q := by
  have hq₂ : q ^ 2 ≤ 1 / 2 := (pow_le_of_le_one hq.le (by linarith) (by decide :
    (2 : ℕ) ≠ 0)).trans (by linarith)
  apply le_trans _ (permutation_moment_tail hf (pow_pos hq 2) hq₂ hb S τ hs)
  exact given_mono_on (prescription_nonempty _ _) fun _ _ he =>
    lt_of_le_of_lt (sparse_threshold hq hu) he

def mask (A : Finset P) (p : P) : ℝ := flag (p ∈ A)

theorem mask_sum (A : Finset P) : ∑ p, mask A p = (A.card : ℝ) := by
  have h := Finset.sum_boole (R := ℝ) (fun p => p ∈ A) Finset.univ
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro p _
  by_cases hp : p ∈ A <;> simp [mask, flag, hp]

theorem mask_restrict (A : Finset P) (f : P → ℝ) :
    ∑ p, mask A p * f p = ∑ p ∈ A, f p := by
  simp only [mask, flag, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

omit [Fintype P] in
theorem mask_fixed (A S : Finset P) : ∑ p ∈ S, mask A p ≤ (S.card : ℝ) := by
  simpa [mask] using Finset.sum_le_sum (s := S) (fun p _ => flag_le_one (p ∈ A))

omit [Fintype V] in
theorem hit_stat_eq (A : Finset P) (Z : Finset V) (σ : P ≃ V) :
    linearStat (mask A) Z σ = ((Z ∩ A.image σ).card : ℝ) := by
  rw [linearStat, total]
  change (∑ p, mask A p * flag (σ p ∈ Z)) = _
  rw [mask_restrict A (fun p => flag (σ p ∈ Z)),
    ← Finset.sum_image (f := fun v => flag (v ∈ Z)) (fun _ _ _ _ h => σ.injective h)]
  have h := Finset.sum_boole (R := ℝ) (fun v => v ∈ Z) (A.image σ)
  rw [Finset.filter_mem_eq_inter, Finset.inter_comm] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro v _
  by_cases hv : v ∈ Z <;> simp [flag, hv]

/-- The ambient size parameter may exceed the number of remaining positions. -/
theorem hit_mean (h : Scale q N) (hn : N / 2 ≤ Fintype.card P)
    (hp : (A.card : ℝ) * Z.card ≤ 1024 * N) :
    MeanBound (3 * momentOrder (q ^ 2)) (linearStat (mask A) Z) (8192 * (q ^ 8)⁻¹) := by
  intro T τ ht
  have hf := free_mass_le T (a := mask A) (fun _ => flag_nonneg _)
  rw [mask_sum] at hf
  exact (linear_mean_le T τ (a := mask A) (fun _ => flag_nonneg _) Z).trans
    (sparse_hits_cost h (by exact_mod_cast ht) hn (mask_fixed A T)
      ((mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans hp))

theorem hit_tail (h : Scale q N) (hu : q ≤ 1 / 1024) (hn : N / 2 ≤ Fintype.card P)
    (hp : (A.card : ℝ) * Z.card ≤ 1024 * N) (τ : P ≃ V)
    (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {σ | ((Z ∩ A.image σ).card : ℝ) > (q ^ 10)⁻¹} ≤ rate q := by
  have ht := sparse_tail h.1 hu (linear_local_two (a := mask A) (fun _ => flag_nonneg _) Z)
    (hit_mean h hn hp) τ hs
  simp_rw [← hit_stat_eq]
  exact ht

def pairMask (A : Finset P) (p r : P) := mask A p * mask A r

theorem mass_pairMask (A : Finset P) : mass (pairMask A) = (A.card : ℝ) ^ 2 := by
  simp only [mass, pairMask, ← Finset.mul_sum, ← Finset.sum_mul, mask_sum, sq]

omit [Fintype V] in
theorem edge_stat_eq (A : Finset P) (G : SimpleGraph V) (σ : P ≃ V) :
    pairStat (pairMask A) G.Adj σ = ((edgePairs G (A.image σ) (A.image σ)).card : ℝ) := by
  rw [edgePairs_sum, Finset.sum_image (fun _ _ _ _ h => σ.injective h),
    pairStat, total, Fintype.sum_prod_type]
  simp only [pairTerm, pairMask, mul_assoc, ← Finset.mul_sum]
  rw [mask_restrict A (fun p => ∑ r, mask A r * flag (G.Adj (σ p) (σ r)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
  exact mask_restrict A _

theorem orderedPairs_le {D : ℝ} {R : V → V → Prop}
    (hd : ∀ v, ((partners R v).card : ℝ) ≤ D) :
    ((orderedPairs R).card : ℝ) ≤ (Fintype.card V : ℝ) * D := by
  rw [orderedPairs, ← Finset.sum_boole, Fintype.sum_prod_type]
  have he (v : V) : (∑ w, if R v w then (1:ℝ) else 0) ≤ D := by
    rw [Finset.sum_boole]
    exact hd v
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => he v)

theorem sparse_degree_cost (h : Scale q N) {m : ℝ} (hm : 0 ≤ m)
    (ha : m ≤ 2 * blockCap q) :
    m ^ 2 * (6 * q ^ 999 * N) ≤ 1536 * N := by
  have hq := h.1
  have hc := h.cap_power (i := 2) (e := 999) (by decide)
  have hp : m ^ 2 * q ^ 999 ≤ 64 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm ha 2)
      (by positivity : 0 ≤ q ^ 999)).trans
    rw [mul_pow, mul_assoc]
    linarith
  rw [show m ^ 2 * (6 * q ^ 999 * N) = 6 * (m ^ 2 * q ^ 999) * N by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) h.pos.le

theorem edge_mean (h : Scale q (Fintype.card P))
    (ha : (A.card : ℝ) ≤ 2 * blockCap q)
    {G : SimpleGraph V}
    (hd : ∀ v, ((partners G.Adj v).card : ℝ) ≤ 6 * q ^ 999 * Fintype.card P) :
    MeanBound (3 * momentOrder (q ^ 2)) (pairStat (pairMask A) G.Adj) (8192 * (q ^ 8)⁻¹) := by
  intro T τ ht
  let n : ℝ := Fintype.card P
  let d := 6 * q ^ 999 * n
  have hq := h.1
  have hd₀ : 0 ≤ d := by unfold d n; positivity
  have hk : (T.card : ℝ) ≤ 3 * (momentOrder (q ^ 2) : ℝ) := by exact_mod_cast ht
  have hm : 2 ≤ freeSize T := (h.remaining hk (Nat.cast_nonneg _)).2
  have hm₀ (p : P) : 0 ≤ mask A p := flag_nonneg _
  have hb (U : Finset P) : ∑ p ∈ U, mask A p ≤ (A.card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hm₀ p).trans_eq
      (mask_sum A)
  have hcost := sparse_degree_cost h (Nat.cast_nonneg _) ha
  apply (pair_mean_le τ hm (K := pairMask A) (a := mask A)
    (fun p r => mul_nonneg (hm₀ p) (hm₀ r)) (fun _ _ => le_rfl)
    (fun _ _ he => he.symm) (fun _ he => he.ne rfl) hd).trans
  apply sparse_pair_cost h hk (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => hm₀ p)
    (mask_fixed A T)
  · apply le_trans _ hcost
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb T) (hb Tᶜ)
      (Finset.sum_nonneg fun p _ => hm₀ p) (Nat.cast_nonneg _)) hd₀
  · have he := orderedPairs_le hd
    rw [← Fintype.card_congr τ] at he
    rw [mass_pairMask]
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
    change (A.card : ℝ) ^ 2 * (n * d) ≤ 1536 * n ^ 2
    rw [show (A.card : ℝ) ^ 2 * (n * d) = (A.card : ℝ) ^ 2 * d * n by ring,
      sq n, ← mul_assoc (1536:ℝ)]
    exact mul_le_mul_of_nonneg_right hcost h.pos.le

/-- We use the stronger ordered-edge bound, uniformly also when the two blocks coincide. -/
theorem edge_tail (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (ha : (A.card : ℝ) ≤ 2 * blockCap q) {G : SimpleGraph V}
    (hd : ∀ v, ((partners G.Adj v).card : ℝ) ≤ 6 * q ^ 999 * Fintype.card P)
    (τ : P ≃ V) (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real
      {σ | ((edgePairs G (A.image σ) (A.image σ)).card : ℝ) > (q ^ 10)⁻¹} ≤ rate q := by
  have hf (p r : P) : 0 ≤ pairMask A p r := mul_nonneg (flag_nonneg _) (flag_nonneg _)
  simp_rw [← edge_stat_eq]
  exact sparse_tail h.1 hu (pair_local hf G.Adj) (edge_mean h ha hd) τ hs

omit [Fintype V] in
/-- The exact factor of two for every induced subgraph. -/
theorem edgePairs_twice (G : SimpleGraph V) (U : Finset V) :
    (edgePairs G U U).card = 2 * Shared.inducedEdges G (U : Set V) := by
  let H := G.induce (U : Set V)
  let e : ↥(edgePairs G U U) ≃ H.Dart := {
    toFun := fun z =>
      let h := (mem_edgePairs G U U z.val).mp z.property
      ⟨(⟨z.val.1,h.1.1⟩, ⟨z.val.2,h.1.2⟩), h.2⟩
    invFun := fun d => ⟨(d.fst.val,d.snd.val), (mem_edgePairs G U U _).mpr
      ⟨⟨d.fst.property, d.snd.property⟩, d.adj⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, H.dart_card_eq_twice_card_edges]
  change _ = 2 * Nat.card H.edgeSet
  rw [Nat.card_eq_fintype_card, H.card_edgeSet]

end Papers.Paper01.Blocks
