module

public import Papers.Paper01.Blocks.GraphProblem

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

variable {U : Finset X} {Z : Finset V}

/-- The target only needs a local bound on squares that meet the source. -/
structure Thin (L : Layout P X J) (π : P ≃ V) (q : ℝ) (U : Finset X) (Z : Finset V) :
    Prop where
  light : Light L q U
  localTarget : ∀ j, (U ∩ rowsAt L j).Nonempty →
    ((Z ∩ colsAt L π j).card : ℝ) ≤ (q^10)⁻¹

omit [Fintype P] [Fintype X] [Fintype V] in
theorem small_fraction {m : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hm : (q^200)⁻¹ ≤ m) : (q^10)⁻¹ * (q^10)⁻¹ ≤ q^100*m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (pow_nonneg hq.le _))
  rw [← mul_inv,← pow_add,inv_le_iff_one_le_mul₀ (pow_pos hq _)]
  rw [mul_right_comm,← pow_add,← div_eq_mul_inv,one_le_div (pow_pos hq _)]
  exact pow_le_pow_of_le_one hq.le hu (by decide)

omit [Fintype V] in
theorem Thin.square_mass (h : Thin L π q U Z) (hq : 0 < q) (hu : q ≤ 1) (j : J) :
    entryMass L (rectangle L π U Z ∩ square L j) ≤ q^100 := by
  have hc : (rectangle L π U Z ∩ square L j).card ≤
      (U ∩ rowsAt L j).card * (Z ∩ colsAt L π j).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun i => (i.2,π i.1))
    · intro i hi
      obtain ⟨hr,hs⟩ := Finset.mem_inter.mp hi
      obtain ⟨_,hx,hv⟩ := (rectangle_iff ..).mp hr
      obtain ⟨hp,hy⟩ := Finset.mem_product.mp hs
      exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hx,hy⟩,Finset.mem_inter.mpr
        ⟨hv,Finset.mem_image.mpr ⟨_,hp,rfl⟩⟩⟩
    exact fun _ _ _ _ he => Prod.ext (π.injective (congrArg Prod.snd he)) (congrArg Prod.fst he)
  rw [mass_of_subset L (j := j) Finset.inter_subset_right, div_le_iff₀ (size_pos L j)]
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_mul]
  rcases (U ∩ rowsAt L j).eq_empty_or_nonempty with hz|hz
  · rw [hz,Finset.card_empty,Nat.cast_zero,zero_mul]; positivity
  exact (mul_le_mul (h.light j).2 (h.localTarget j hz) (Nat.cast_nonneg _) (by positivity)).trans
    (small_fraction hq hu (h.light j).1)

omit [Fintype V] in
theorem Thin.test (h : Thin L π q U Z) (hq : 0 < q) (hu : q ≤ 1)
    (hm : entryMass L (rectangle L π U Z) ≤ 10) :
    SmallTest L q (rectangle L π U Z) :=
  ⟨fun _ he => ((rectangle_iff ..).mp he).1,hm,fun l =>
    (mass_mono L (Finset.inter_subset_inter (Finset.Subset.refl _) (line_square L l))).trans
      (h.square_mass hq hu _)⟩

end Papers.Paper01.Blocks
