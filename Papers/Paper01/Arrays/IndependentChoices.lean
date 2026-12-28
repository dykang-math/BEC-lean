module

public import Papers.Shared.Probability.PairCharge
public import Papers.Paper01.Arrays.SwitchConflict

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared Shared.Hits Shared.Draws MeasureTheory ProbabilityTheory

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}
  {u v : Switch P X} {D : Menu P X}

variable {U : Finset (P × X)}
variable {F : ↥H → Menu P X}

variable {I W : Type*} [Fintype I] {k K : ℕ} {x : ℝ}

/-- Independent uniform choices with binary exclusions. The conditional charge
is computed by fixing one outcome and sampling each other coordinate. -/
theorem A1.choose_options (h₁ : A1 L T d o s q) (hs : Large C (d * 2 + o) k s)
    (D : I → Finset W) (hn : ∀ i, (D i).Nonempty) (dest : I → J)
    (add : I → W → Finset (P × X)) (bad : I → I → W → W → Prop)
    (hsym : ∀ i j a b, bad i j a b → bad j i b a)
    (ha : ∀ i, ∀ a ∈ D i, add i a ⊆ square L (dest i))
    (hl : 2 ≤ hitLimit s) (hk : hitLimit s ≤ K) (hu : (K : ℝ) ≤ s ^ k)
    (hb : (K:ℝ) * (2*x) ≤ 1/8)
    (hp : ∀ i, ∀ a ∈ D i, (∑ j, freq (D j) (bad i j a)) ≤ x)
    (ht : ∀ U ∈ T, (∑ i, freq (D i) (fun a => (U ∩ add i a).Nonempty)) ≤ C) :
    ∃ g : I → W, (∀ i, g i ∈ D i) ∧
      (∀ i j, i ≠ j → ¬ bad i j (g i) (g j)) ∧
      ∀ U ∈ T, (Finset.univ.filter fun i => (U ∩ add i (g i)).Nonempty).card ≤
        hitLimit s - 1 := by
  let V := fun i => ↥(D i)
  let m : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
  let m₁ : ∀ i, MeasurableSingletonClass (V i) := fun _ => ⟨fun _ => trivial⟩
  let n : ∀ i, Nonempty (V i) := fun i => by
    obtain ⟨a,ha⟩ := hn i
    exact ⟨⟨a,ha⟩⟩
  let μ : ∀ i, Measure (V i) := fun i => Listed.law (V i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    change @IsProbabilityMeasure (V i) ⊤ (Listed.law _)
    infer_instance
  let R : Rule V := fun i j a b => bad i j a.val b.val
  let write := fun i (ω : ∀ i, V i) => add i (ω i).val
  have hweight (i : I) : (K:ℝ) * resourceWeight endpoints
      (fun r => (Measure.pi μ).real (pairEvent R r)) i ≤ 1/8 := by
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pair_charge R μ (fun _ _ _ _ => hsym _ _ _ _) i
    intro a
    apply le_trans _ (hp i a.val a.property)
    apply Finset.sum_le_sum
    intro j _
    exact (freq_eq_law (D j) (bad i j a.val)).symm.le
  have hhit (U : ↥T) (i : I) :
      MeasurableSet[coordinate V i] (hitEvents T write U i) :=
    coord_event i (V := V) (U := {a | (U.val ∩ add i a.val).Nonempty}) (by trivial)
  have hcost (U : ↥T) :
      ∑ i, (Measure.pi μ).real (hitEvents T write U i) ≤ C := by
    apply le_trans _ (ht U.val U.property)
    apply Finset.sum_le_sum
    intro i _
    have he := coord_prob μ i (U := {a | (U.val ∩ add i a.val).Nonempty}) (by trivial)
    exact (he.trans (freq_eq_law (D i) (fun a => (U.val ∩ add i a).Nonempty)).symm).le
  have htwo (r : I × I) := endpoints_card r
  have hpos := h₁.avoid_hits (add := write) (dest := dest) hs (coord_le (V := V))
    (indep_coordinates μ) (pair_on R) hhit (fun i ω => ha i _ (ω i).property)
    hk hu (fun r => ⟨(htwo r).1,(htwo r).2.trans (hl.trans hk)⟩) hweight hcost
  have hex : (success (pairEvent R) T write s).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨ω,hω⟩ := hex
  obtain ⟨hsafe,hfew⟩ := (mem_success (lt_of_lt_of_le (by decide : 0 < 2) hl)).mp hω
  exact ⟨fun i => (ω i).val,fun i => (ω i).property,
    fun i j hne hbad => hsafe (i,j) ⟨hne,hbad⟩,hfew⟩

end Papers.Paper01.Arrays
