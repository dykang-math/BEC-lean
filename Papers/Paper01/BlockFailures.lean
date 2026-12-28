module

public import Papers.Paper01.BlockPairTail
public import Papers.Paper01.BlockRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V] [Fintype J]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {L : Layout P X J} {q s B B' : ℝ} {d o : ℕ} {S : Finset P}

def rate (q : ℝ) := Real.exp (-1 / (2 * q ^ 2))

omit [Fintype P] in
theorem room_for_one (hq : 0 < q) (hu : q ≤ 1 / 2) (hs : S.card ≤ 3) :
    S.card + 1 ≤ momentOrder (q ^ 2) := by
  rw [block_order]
  have hh : (4 : ℝ) ≤ (q ^ 4)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pow_pos hq 4)]
    exact (pow_le_pow_left₀ hq.le hu 4).trans (by norm_num)
  have h4 : 4 ≤ ⌈(q ^ 4)⁻¹⌉₊ := by exact_mod_cast hh.trans (Nat.le_ceil _)
  omega

theorem rate_nonneg (q : ℝ) : 0 ≤ rate q := (Real.exp_pos _).le

/-- Event for a single row and a candidate column from the chosen block. -/
def pairViolation (L : Layout P X J) (G : SimpleGraph X) [DecidableRel G.Adj]
    (F : SimpleGraph V) (q : ℝ) (x : X) (v : V) (π : P ≃ V) : Prop :=
  Light L q (G.neighborFinset x) ∧ gain L G F π x v >
    (t G x : ℝ) * t F v / (Fintype.card P : ℝ) ^ 2 + 7 * q ^ 2

def rectangleViolation (L : Layout P X J) (q : ℝ) (U : Finset X) (Z : Finset V)
    (π : P ≃ V) : Prop :=
  Light L q U ∧ blockMass L π U Z > (U.card : ℝ) * Z.card / Fintype.card P + 11 * q ^ 2

def entryFailure (L : Layout P X J) (j : J) (E : X → V → (P ≃ V) → Prop) :
    Set (P ≃ V) :=
  {π | ∃ x ∈ rowsAt L j, ∃ v ∈ colsAt L π j, E x v π}

omit [Fintype X] [Fintype J] in
theorem entryFailure_bound (L : Layout P X J) (j : J) (E : X → V → (P ≃ V) → Prop)
    (τ : P ≃ V) {c : ℝ}
    (he : ∀ x p, (given (prescription S τ)).real {π | E x (π p) π} ≤ c) :
    (given (prescription S τ)).real (entryFailure L j E) ≤ (size L j : ℝ) ^ 2 * c := by
  have heq : (((rowsAt L j) ×ˢ slots L j).card : ℝ) = (size L j : ℝ) ^ 2 := by
    rw [Finset.card_product, rows_card, Nat.cast_mul, sq]
    rfl
  rw [← heq]
  apply given_union_bound (prescription_nonempty _ _) _ _ (fun i => {π | E i.1 (π i.2) π})
  · rintro π ⟨x,hx,v,hv,h⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(x,p),Finset.mem_product.mpr ⟨hx,hp⟩,h⟩
  · exact fun _ _ => he _ _

theorem j5_block (L : Layout P X J) (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (j : J) (τ : P ≃ V)
    (hS : S.card + 1 ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real (entryFailure L j (pairViolation L G F q)) ≤
      (size L j : ℝ) ^ 2 * rate q := by
  apply entryFailure_bound
  intro x p
  by_cases hl : Light L q (G.neighborFinset x)
  · apply le_trans _ (j5_at_position hz hq hu hl p τ ((Finset.card_insert_le p S).trans hS))
    apply given_mono_on (prescription_nonempty _ _)
    exact fun _ _ he => he.2
  · refine le_trans (le_of_eq (given_zero_on (prescription_nonempty _ _) ?_)) (rate_nonneg q)
    exact fun _ _ he => hl he.1

theorem j4_rows (L : Layout P X J) (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (hq : 0 < q) (hu : q ≤ 1 / 2) (j : J) (τ : P ≃ V)
    (hS : S.card + 1 ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real (entryFailure L j
      (fun x v => rectangleViolation L q (G.neighborFinset x) (F.neighborFinset v))) ≤
      (size L j : ℝ) ^ 2 * rate q := by
  apply entryFailure_bound
  intro x p
  by_cases hl : Light L q (G.neighborFinset x)
  · have hx : ((G.neighborFinset x).card : ℝ) ≤ 2 * B := by
      rw [G.card_neighborFinset_eq_degree]
      exact ((Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans hz.1).trans
        (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hz.1) (by norm_num))
    apply le_trans _ (j4_neighborhood hz hq hu hl hx p τ ((Finset.card_insert_le p S).trans hS))
    apply given_mono_on (prescription_nonempty _ _)
    exact fun _ _ he => he.2
  · refine le_trans (le_of_eq (given_zero_on (prescription_nonempty _ _) ?_)) (rate_nonneg q)
    exact fun _ _ he => hl he.1

/-- A marked source vertex selects its entire paired column block. -/
def testFailure (L : Layout P X J) (F : SimpleGraph V) [DecidableRel F.Adj] (q : ℝ)
    (tst : GraphTest X V) : Set (P ≃ V) :=
  match tst.2 with
  | .inl Z => {π | rectangleViolation L q tst.1 Z π}
  | .inr z => {π | ∃ v ∈ colsAt L π (L.slot (L.rows.symm z)),
      rectangleViolation L q tst.1 (F.neighborFinset v) π}

variable {tests : Finset (GraphTest X V)} {M : ℝ}

theorem j4_single_test (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (hq : 0 < q) (hu : q ≤ 1 / 2)
    (hm : ∀ j, (size L j : ℝ) ≤ M) (hm₁ : 1 ≤ M)
    (τ : P ≃ V) (hS : S.card + 1 ≤ momentOrder (q ^ 2))
    (tst : GraphTest X V) (hmem : tst ∈ tests) :
    (given (prescription S τ)).real (testFailure L F q tst) ≤ M * rate q := by
  have hx := (ht.1 tst hmem).1
  have hy := (ht.1 tst hmem).2
  obtain ⟨h,hp⟩ := scale_of_z1 hz hq hu
  rcases tst with ⟨U,Z|z⟩
  · change (Z.card : ℝ) ≤ 2 * B' at hy
    apply le_trans _ (le_mul_of_one_le_left (rate_nonneg q) hm₁)
    by_cases hl : Light L q U
    · apply le_trans _ (j4_tail h hl hx hy hp τ ((Nat.le_succ _).trans hS))
      apply given_mono_on (prescription_nonempty _ _)
      exact fun _ _ he => he.2
    · refine le_trans (le_of_eq (given_zero_on (prescription_nonempty _ _) ?_)) (rate_nonneg q)
      exact fun _ _ he => hl he.1
  · let j := L.slot (L.rows.symm z)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hm j) (rate_nonneg q))
    apply given_union_bound (prescription_nonempty _ _) _ (slots L j)
      (fun p => {π | rectangleViolation L q U (F.neighborFinset (π p)) π})
    · rintro π ⟨v,hv,hv'⟩
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hv
      exact ⟨p,hp',hv'⟩
    · intro p _
      by_cases hl : Light L q U
      · apply le_trans _ (j4_neighborhood hz hq hu hl hx p τ ((Finset.card_insert_le p S).trans hS))
        apply given_mono_on (prescription_nonempty _ _)
        exact fun _ _ he => he.2
      · refine le_trans (le_of_eq (given_zero_on (prescription_nonempty _ _) ?_)) (rate_nonneg q)
        exact fun _ _ he => hl he.1

def testsFailure (L : Layout P X J) (F : SimpleGraph V) [DecidableRel F.Adj] (q : ℝ)
    (tests : Finset (GraphTest X V)) (j : J) : Set (P ≃ V) :=
  {π | ∃ t ∈ tests, (t.1 ∩ rowsAt L j).Nonempty ∧ π ∈ testFailure L F q t}

theorem j4_tests (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (hq : 0 < q) (hu : q ≤ 1 / 2)
    (hm : ∀ j, (size L j : ℝ) ≤ M) (hm₁ : 1 ≤ M)
    (τ : P ≃ V) (hS : S.card + 1 ≤ momentOrder (q ^ 2)) (j : J) :
    (given (prescription S τ)).real (testsFailure L F q tests j) ≤
      size L j * (s ^ o * (M * rate q)) := by
  let incident := fun x => tests.filter fun t => x ∈ t.1 ∨ t.2 = Sum.inr x
  rw [← rows_card]
  apply given_union_bound (prescription_nonempty _ _) _ (rowsAt L j)
    (fun x => {π | ∃ t ∈ incident x, π ∈ testFailure L F q t})
  · rintro π ⟨t,ht',⟨x,hx⟩,he⟩
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
    exact ⟨x,hb,t,Finset.mem_filter.mpr ⟨ht',Or.inl ha⟩,he⟩
  · intro x _
    have hc : ((incident x).card : ℝ) ≤ s ^ o := ht.2 x
    apply le_trans _ (mul_le_mul_of_nonneg_right hc
      (mul_nonneg (zero_le_one.trans hm₁) (rate_nonneg q)))
    apply given_union_bound (prescription_nonempty _ _) _ (incident x) (testFailure L F q)
    · exact fun _ he => he
    · exact fun t hmem => j4_single_test hz ht hq hu hm hm₁ τ hS t (Finset.mem_filter.mp hmem).1

/-- J4 and J5 only, at one block. -/
def blockFailure (L : Layout P X J) (G : SimpleGraph X) [DecidableRel G.Adj]
    (F : SimpleGraph V) [DecidableRel F.Adj] (q : ℝ) (tests : Finset (GraphTest X V))
    (j : J) : Set (P ≃ V) :=
  testsFailure L F q tests j ∪ entryFailure L j
    (fun x v => rectangleViolation L q (G.neighborFinset x) (F.neighborFinset v)) ∪
    entryFailure L j (pairViolation L G F q)

theorem j45_block (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (hq : 0 < q) (hu : q ≤ 1 / 2)
    (hm : ∀ j, (size L j : ℝ) ≤ M) (hm₁ : 1 ≤ M)
    (τ : P ≃ V) (hS : S.card ≤ 3) (j : J) :
    (given (prescription S τ)).real (blockFailure L G F q tests j) ≤
      ((size L j : ℝ) * s ^ o * M + 2 * (size L j : ℝ) ^ 2) * rate q := by
  have hh := room_for_one hq hu hS
  have hc := prescription_nonempty S τ
  exact (given_union_two hc (given_union_two hc (j4_tests hz ht hq hu hm hm₁ τ hh j)
    (j4_rows L hz hq hu j τ hh)) (j5_block L hz hq hu j τ hh)).trans_eq (by ring)

def blockCap (q : ℝ) : ℕ := 2 * ⌈(q ^ 200)⁻¹⌉₊

/-- Joint conditional probability for the independent row and column draws.
Only the number of prescriptions on the column draw enters the moment bound. -/
theorem j45_two_draws (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (ht : GraphZ3 o s B B' tests) (hq : 0 < q) (hu : q ≤ 1 / 2)
    (slot : P → J) (hs : Function.Surjective slot)
    (hm : ∀ j, (Finset.univ.filter fun p => slot p = j).card ≤ blockCap q)
    (T : Finset P) (σ : P ≃ X) (τ : P ≃ V) (hS : S.card ≤ 3) (j : J) :
    (given (prescription T σ ×ˢ prescription S τ)).real
      {z | z.2 ∈ blockFailure ⟨slot,z.1,hs⟩ G F q tests j} ≤
        ((size ⟨slot,σ,hs⟩ j : ℝ) * s ^ o * blockCap q + 2 * (size ⟨slot,σ,hs⟩ j : ℝ) ^ 2) *
          rate q := by
  apply given_product_le (prescription_nonempty _ _) (prescription_nonempty _ _)
  intro ρ _
  have hm₁ : 1 ≤ (blockCap q : ℝ) := by
    have : 0 < ⌈(q ^ 200)⁻¹⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast (show 1 ≤ blockCap q by unfold blockCap; omega)
  exact j45_block (L := ⟨slot,ρ,hs⟩) hz ht hq hu
    (fun i => Nat.cast_le.mpr (hm i)) hm₁ τ hS j

omit [Fintype X] [Fintype J] in
/-- On the manuscript's lower size bound, Light is precisely its intersection test. -/
theorem light_iff (hm : ∀ j, ⌈(q ^ 200)⁻¹⌉₊ ≤ size L j) (U : Finset X) :
    Light L q U ↔ ∀ j, ((U ∩ rowsAt L j).card : ℝ) ≤ (q ^ 10)⁻¹ :=
  ⟨fun h j => (h j).2, light_of_ceil L hm⟩

end Papers.Paper01.Blocks
