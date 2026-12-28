module

public import Papers.Paper01.StabilityProof
public import Papers.Paper01.PartsProof
public import Papers.Paper01.StructuralScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Paper01.Conclusions

open scoped Classical
open Papers.Shared

open Filter Parts Scales

variable {n k : ℕ} {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} {F : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel F.Adj]

/-- Section 11.2 uses the smaller denominator Δ² for the total gap. -/
def normalizedGap (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ x, (1 - (t G x:ℝ) / (G.maxDegree:ℝ)^2)

theorem normalizedGap_mul (hΔ : 0 < H.maxDegree) :
    normalizedGap H * (H.maxDegree:ℝ)^2 = ∑ x, neighborhoodGap H x := by
  have hp : 0 < (H.maxDegree:ℝ) := Nat.cast_pos.mpr hΔ
  rw [normalizedGap,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity),neighborhoodGap]

theorem normalizedGap_bounds (hc : Fintype.card V = n)
    (hw : ObstructionWitness n H F) (hd : 1 ≤ d H F) :
    (∀ η : ℝ, η*(lowVertices H η).card ≤ normalizedGap H) ∧
      normalizedGap H < delta (d H F)^2*n := by
  have hp := (maxDegrees_pos H F hd).1
  have hΔ : 0 < (H.maxDegree:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hp) _
  constructor
  · intro η
    apply (mul_le_mul_iff_left₀ hΔ).mp
    rw [normalizedGap_mul hp]
    exact lowVertices_le_sum_gap H η
  apply (mul_lt_mul_iff_left₀ hΔ).mp
  rw [normalizedGap_mul hp,sum_neighborhoodGap H hc,← order_mul_averageT H hc (hw.order_pos hd)]
  linarith only [mul_lt_mul_of_pos_left (hw.averageT_lower hd)
    (Nat.cast_pos.mpr (hw.order_pos hd) : 0 < (n:ℝ))]

theorem eventual_cover_parameters :
    ∀ᶠ k : ℕ in atTop, 4 ≤ k ∧ 2*delta k ≤ (structuralEpsilon (k+1))^100 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (separate_nat (i := 1) (j := 2) (by decide) (by decide)
      (show (0:ℝ) < 1/2 by norm_num) 100)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 4,eventually_parameter_bounds]
    with k hk hl ht
  have h := ha (k+1) (by omega)
  rw [decay_one,decay_two (by omega)] at h
  have hp : psi (k+1)^8 ≤ psi (k+1) :=
    pow_le_of_le_one (psi_pos _).le (psi_le_one (by omega)) (by decide)
  exact ⟨hl,by linarith only [ht.2,hp,h]⟩

theorem delta_width (hk : 4 ≤ k) (hd : k ≤ H.maxDegree) :
    2 ≤ delta k * width H := by
  have hm : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  calc
    (2:ℝ) ≤ Real.sqrt k := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
    _ ≤ (k:ℝ)^(-(1:ℝ)/100000+1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = delta k * k := by rw [Real.rpow_add hp,Real.rpow_one,delta]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hd).trans (width_ge H)) (delta_pos (by omega)).le

/-- Deficit above 2δ forces membership even with Δ² instead of (Δ+1)². -/
theorem deficit_high_mem {δ : ℝ} (h : 2 ≤ δ*width H) {x : V}
    (hx : 2*δ ≤ vertexDeficit H x) : x ∈ lowVertices H δ := by
  have hb := width_pos H
  have hd := (show 0 ≤ (2:ℝ) by norm_num).trans h
  have hδ := nonneg_of_mul_nonneg_left hd hb
  have hu : (t H x:ℝ) ≤ (1-2*δ)*(width H)^2 := by
    rw [vertexDeficit, le_sub_comm] at hx
    rw [width_eq]
    exact (div_le_iff₀ (by positivity)).mp hx
  rw [mem_lowVertices]
  apply hu.trans
  have he := mul_le_mul_of_nonneg_right h hb.le
  rw [width_eq] at he ⊢
  have hd' := mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) H.maxDegree)
  linarith only [he,hδ,hd']

/-- One choice of side and one family of parts work for every η. -/
def DenseSide (n k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  let ε := structuralEpsilon (k+1)
  (1-delta k^2)*(G.maxDegree:ℝ)^2 < averageT G ∧
  (∀ η : ℝ, η*(lowVertices G η).card ≤ normalizedGap G) ∧
  normalizedGap G < delta k^2*n ∧
  ∃ Z, Decomposition G ε (2*delta k) Z ∧
    outside G ε Z ⊆ lowVertices G (delta k) ∧
    (1-delta k)*n < ((Z.biUnion (cluster G ε)).card:ℝ)

theorem dense_side (hc : Fintype.card V = n) (hw : ObstructionWitness n H F)
    (hd : 4 ≤ d H F)
    {Z : Finset V} (hZ : Decomposition H (structuralEpsilon (d H F+1)) (2*delta (d H F)) Z) :
    DenseSide n (d H F) H := by
  have hk : 1 ≤ d H F := by omega
  have hb := delta_width hd (min_le_left H.maxDegree F.maxDegree)
  have hs : outside H (structuralEpsilon (d H F+1)) Z ⊆ lowVertices H (delta (d H F)) :=
    fun _ hv => deficit_high_mem hb (hZ.high _ hv)
  have hh := normalizedGap_bounds hc hw hk
  refine ⟨hw.averageT_lower hk,hh.1,hh.2,Z,hZ,hs,?_⟩
  have hlt := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hs)).trans_lt
    (hw.card_lowVertices_lt hc hk)
  have he := congrArg (Nat.cast : ℕ → ℝ)
    (Finset.card_add_card_compl (Z.biUnion (cluster H (structuralEpsilon (d H F+1)))))
  rw [Nat.cast_add,hc] at he
  rw [outside] at hlt
  linarith only [hlt,he]

/-- No side is chosen before the obstruction theorem. The degree threshold
does not depend on the order, on the larger degree, or on the test level. -/
theorem cover_of_nonpacking :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
        D₀ ≤ d H F → d H F * b H F ≤ n → ¬ Packs H F →
        DenseSide n (d H F) H ∨ DenseSide n (d H F) F := by
  obtain ⟨d₀,hd,hobs⟩ := lemma31
  obtain ⟨s₀,_,hparts⟩ := lemma61
  obtain ⟨a,ha⟩ := eventually_atTop.mp eventual_cover_parameters
  refine ⟨max d₀ (max s₀ a),hd.trans_le (le_max_left _ _),?_⟩
  intro n V W _ _ hV hW H F _ _ hl hu hfail
  obtain ⟨ho,hp⟩ := max_le_iff.mp hl
  obtain ⟨hs,hk⟩ := max_le_iff.mp hp
  obtain ⟨hq,ht⟩ := ha (d H F) hk
  have hγ := mul_pos (by norm_num : (0:ℝ) < 2) (delta_pos (hd.trans_le ho))
  have hz := hparts (d H F+1) (by omega)
  rcases hobs n V W hV hW H F ho hu hfail with hw|hw
  · have h := hz V H (Nat.succ_le_succ (min_le_left _ _)) _ hγ ht
    obtain ⟨Z,hZ⟩ := h.1
    exact Or.inl (dense_side hV hw hq (h.2 Z hZ))
  have h := hz W F (Nat.succ_le_succ (min_le_right _ _)) _ hγ ht
  obtain ⟨Z,hZ⟩ := h.1
  have hD := h.2 Z hZ
  rw [d_comm H F] at hq hD ⊢
  exact Or.inr (dense_side hW hw hq hD)

end Papers.Paper01.Conclusions
