module

public import Papers.Paper01.Conclusions.SingleArray
public import Papers.Paper01.StabilityProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Conclusions

open scoped Classical
open Papers.Shared

open Arrays Blocks Filter

abbrev BipartitePoints (m : ℕ) := Fin (m/2) × Bool × Fin m

/-- For even m, the union of m/2 disjoint copies of K_{m,m}. -/
def bipartite (m : ℕ) : SimpleGraph (BipartitePoints m) where
  Adj x y := x.1 = y.1 ∧ x.2.1 ≠ y.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (m : ℕ) : DecidableRel (bipartite m).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2.1 ≠ y.2.1))

variable {m : ℕ}

theorem bipartite_order (he : Even m) : Fintype.card (BipartitePoints m) = m^2 := by
  simp only [BipartitePoints,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [← mul_assoc,show m / 2 * 2 = m by obtain ⟨c,hc⟩ := he; omega,sq]

theorem bipartite_degree (x : BipartitePoints m) : (bipartite m).degree x = m := by
  let f : Fin m → BipartitePoints m := fun i => (x.1,!x.2.1,i)
  have hf : Function.Injective f := fun _ _ h => congrArg (fun y => y.2.2) h
  have h : (bipartite m).neighborFinset x = Finset.univ.image f := by
    ext ⟨j,b,v⟩
    rw [SimpleGraph.mem_neighborFinset]
    change x.1 = j ∧ x.2.1 ≠ b ↔ _
    cases hx : x.2.1 <;> cases b <;> simp [f,hx]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,Finset.card_image_of_injective _ hf,
    Finset.card_univ,Fintype.card_fin]

theorem bipartite_free (m : ℕ) : (bipartite m).CliqueFree 3 := by
  intro t ht
  obtain ⟨x,y,z,h₁,h₂,h₃,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  have ha : x.2.1 ≠ y.2.1 := h₁.2
  have hb : x.2.1 ≠ z.2.1 := h₂.2
  have hc : y.2.1 ≠ z.2.1 := h₃.2
  cases hx : x.2.1 <;> cases hy : y.2.1 <;> cases hz : z.2.1 <;> simp_all

def blank (V : Type) : ExtraEdges V V := .inl (fun _ => ∅)

/-- Graph incompatibility on the full (unpartitioned) matrix. -/
def fullMatrix (x : BipartitePoints m) :=
  graphProblem (single x) (Equiv.refl _) (bipartite m) (bipartite m)
    (fun _ _ => False) (blank _)

theorem full_rectangle (x : BipartitePoints m) (e : BipartitePoints m × BipartitePoints m) :
    (fullMatrix x).I e =
      (bipartite m).neighborFinset e.1 ×ˢ (bipartite m).neighborFinset e.2 := by
  rw [fullMatrix,graph_neighbors (single_mem x e)]
  ext i
  rw [rectangle_iff,Finset.mem_product,Equiv.refl_apply,Equiv.refl_apply]
  exact ⟨fun h => h.2.symm,fun h => ⟨single_mem x i,h.symm⟩⟩

theorem full_mass (he : Even m) (x : BipartitePoints m)
    (e : BipartitePoints m × BipartitePoints m) :
    entryMass (single x) ((fullMatrix x).I e) = 1 := by
  have hp : 0 < m := Nat.pos_of_ne_zero (by have := x.2.2.isLt; omega)
  rw [single_mass,full_rectangle,Finset.card_product,SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree,bipartite_degree,bipartite_degree,
    bipartite_order he,sq,div_self (by positivity)]

theorem full_gain (x : BipartitePoints m) (e : BipartitePoints m × BipartitePoints m) :
    (fullMatrix x).gain e = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j hj
  exfalso
  let : DecidableEq (BipartitePoints m) := Classical.typeDecidableEq _
  obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
  have adj {e i : BipartitePoints m × BipartitePoints m} (h : i ∈ (fullMatrix x).I e) :
      (bipartite m).Adj e.1 i.1 := by
    rw [full_rectangle] at h
    exact ((bipartite m).mem_neighborFinset _ _).mp (Finset.mem_product.mp h).1
  exact bipartite_free m {e.1,i.1,j.1}
    (SimpleGraph.is3Clique_iff.mpr ⟨e.1,i.1,j.1,adj hi,adj hj,adj hj',rfl⟩)

theorem bipartite_max (hm : 2 ≤ m) : (bipartite m).maxDegree = m := by
  let x : BipartitePoints m := (⟨0,by omega⟩,false,⟨0,by omega⟩)
  exact le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v =>
      (bipartite_degree v).le)
    ((bipartite_degree x).symm.le.trans ((bipartite m).degree_le_maxDegree x))

/-- The same graphs have a block system satisfying all local mass bounds. -/
def SplitMatrix (m : ℕ) (q : ℝ) :=
  ∃ (D : Partition (Fin (m^2)) (Fin (m^2 / ⌈(q^200)⁻¹⌉₊)) q)
    (σ π : Fin (m^2) ≃ BipartitePoints m),
    A4 (graphProblem (D.layout σ) π (bipartite m) (bipartite m)
      (fun _ _ => False) (blank _)) q

theorem bipartite_split :
    ∀ᶠ m : ℕ in atTop, Even m → SplitMatrix m (((Real.log m)^2)⁻¹^5) := by
  obtain ⟨a,_,ha⟩ := choose_blocks 1 0
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop a,single_parameters]
    with m hm hl hp
  intro he
  let G := bipartite m
  let X := BipartitePoints m
  let ζ := ((Real.log m)^2)⁻¹
  let q := ζ^5
  have hg : GraphParameters m ζ ζ q := hp.1
  have hk : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs,hc⟩ := ha m (Nat.cast_le.mpr hl)
  have hq := (graph_scale hg hs).1
  have hf : q^(-(1000:ℝ)) ≤ (m:ℝ) := by
    apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hk _)
      hg.2.2.2.2.2 (by norm_num : -(1000:ℝ) ≤ 0)).trans
    rw [← Real.rpow_mul hk.le,show -(1:ℝ)/1000 * -1000 = 1 by norm_num,Real.rpow_one]
  have hz : GraphZ1 1 (m^2) m q m m G G := by
    have hx : (G.maxDegree:ℝ) ≤ m := Nat.cast_le.mpr (bipartite_max hm).le
    refine ⟨hx,hx,hf,hf,by rw [pow_one],?_⟩
    rw [Nat.cast_pow,← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  have h₃ := graphZ3_empty (V := X) (W := X) 0 hk.le m m
  have h₄ := graphZ4_empty_left (V := X) (W := X) hq.le hk.le m
  have h₂ : GraphZ2 (m^2) ζ ζ G G := by
    have hv : (∀ x, (t G x:ℝ) * averageT G ≤ (1-ζ)*((m^2:ℕ):ℝ)^2) := by
      intro x
      rw [t_eq_zero_of_triangleFree G (bipartite_free m),Nat.cast_zero,zero_mul]
      exact mul_nonneg (sub_nonneg.mpr hp.2.1) (sq_nonneg _)
    exact ⟨hv,hv⟩
  obtain ⟨D,σ,π,h⟩ := hc ζ ζ q hg _ X X (bipartite_order he) (bipartite_order he)
    G G m m (fun _ _ => False) ∅ (blank X) hz h₃ h₄
  have hR : Ready D σ π G G (fun _ _ => False) ∅ (blank X) 1 0 m ζ ζ m m :=
    ⟨h,hs,hg,forbiddenBounds_empty _ hg.1.le hg.1.le,by rwa [Fintype.card_fin],
      by rwa [Fintype.card_fin],h₃,h₄⟩
  exact ⟨D,σ,π,hR.a4⟩

/-- Section 11.3. In the full matrix every rectangle has mass one and gain zero,
while the partitioned instance satisfies A4 and the graphs do pack. -/
theorem bipartite_comparison :
    ∀ᶠ m : ℕ in atTop, Even m →
      let q := ((Real.log m)^2)⁻¹^5
      Fintype.card (BipartitePoints m) = m^2 ∧ (bipartite m).maxDegree = m ∧
      (bipartite m).CliqueFree 3 ∧ Packs (bipartite m) (bipartite m) ∧
      (∀ x : BipartitePoints m, (∀ e, entryMass (single x) ((fullMatrix x).I e) = 1 ∧
        (fullMatrix x).gain e = 0) ∧ ¬ A4 (fullMatrix x) q) ∧ SplitMatrix m q := by
  obtain ⟨d₀,_,_,_,ht⟩ := triangleFree_stability
  filter_upwards [eventually_ge_atTop d₀,eventually_ge_atTop 2,single_parameters,bipartite_split]
    with m hd hm hp hs
  intro he
  have ho := bipartite_order he
  have hx := bipartite_max hm
  have hc := bipartite_free m
  refine ⟨ho,hx,hc,ht _ _ _ ho ho _ _ ?_ ?_ (Or.inl hc),?_,hs he⟩
  · simpa only [d,hx,min_self] using hd
  · simp only [d,b,hx,min_self,max_self,sq,le_refl]
  intro x
  refine ⟨fun e => ⟨full_mass he x e,full_gain x e⟩,?_⟩
  intro hl
  have hv := single_mass_le_of_a4 hl (x,x)
  rw [full_mass he] at hv
  exact (hp.2.2.2.trans (by norm_num : (1:ℝ)/2 < 1)).not_ge hv

end Papers.Paper01.Conclusions
