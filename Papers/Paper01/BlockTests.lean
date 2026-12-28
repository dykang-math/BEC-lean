module

public import Papers.Paper01.LinkGraph
public import Papers.Shared.Probability.ProductExposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V : Type*} [Fintype P] [Fintype X] [Fintype V]
  {A S T : Finset P} {q s B B' : ℝ} {o : ℕ} {tests : Finset (GraphTest X V)}

omit [Fintype P] in
theorem room_for_two (hq : 0 < q) (hu : q ≤ 1 / 2) (hs : S.card ≤ 3) :
    S.card + 2 ≤ momentOrder (q ^ 2) := by
  rw [block_order]
  have hh : (5 : ℝ) ≤ (q ^ 4)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pow_pos hq 4)]
    exact (pow_le_pow_left₀ hq.le hu 4).trans (by norm_num)
  have h5 : 5 ≤ ⌈(q ^ 4)⁻¹⌉₊ := by exact_mod_cast hh.trans (Nat.le_ceil _)
  omega

def testHits (A : Finset P) (q : ℝ) (tst : GraphTest X V) : Set ((P ≃ X) × (P ≃ V)) :=
  {z | ((tst.1 ∩ A.image z.1).card : ℝ) > (q ^ 10)⁻¹ ∨
    match tst.2 with
    | .inl Z => ((Z ∩ A.image z.2).card : ℝ) > (q ^ 10)⁻¹
    | .inr _ => False}

def j3Failure (A : Finset P) (q : ℝ) (tests : Finset (GraphTest X V)) :
    Set ((P ≃ X) × (P ≃ V)) :=
  {z | ∃ t ∈ tests, (t.1 ∩ A.image z.1).Nonempty ∧ z ∈ testHits A q t}

theorem test_hit_tail (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (ha : A.card ≤ blockCap q) (hb : B ≤ 2 * q ^ 1000 * Fintype.card P)
    {Z : Finset V} (hz : (Z.card : ℝ) ≤ 2 * B)
    (τ : P ≃ V) (hs : S.card ≤ momentOrder (q ^ 2)) :
    (given (prescription S τ)).real {π | ((Z ∩ A.image π).card : ℝ) > (q ^ 10)⁻¹} ≤ rate q := by
  apply hit_tail h hu (by linarith [h.pos]) _ τ hs
  have hc : (blockCap q : ℝ) * q ^ 1000 ≤ 4 := by
    simpa using h.cap_power (i := 1) (e := 1000) (by decide)
  apply (mul_le_mul (Nat.cast_le.mpr ha) (hz.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
  rw [show (blockCap q : ℝ) * (2 * (2 * q ^ 1000 * Fintype.card P)) =
    (4 * ((blockCap q : ℝ) * q ^ 1000)) * Fintype.card P by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) h.pos.le

theorem j3_single (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (ha : A.card ≤ blockCap q) (hb : B ≤ 2 * q ^ 1000 * Fintype.card P)
    (hb' : B' ≤ 2 * q ^ 1000 * Fintype.card P) (ht : GraphZ3 o s B B' tests)
    (σ : P ≃ X) (τ : P ≃ V) (hT : T.card ≤ momentOrder (q ^ 2))
    (hS : S.card ≤ momentOrder (q ^ 2)) (t : GraphTest X V) (hmem : t ∈ tests) :
    (given (prescription T σ ×ˢ prescription S τ)).real (testHits A q t) ≤ 2 * rate q := by
  obtain ⟨hx,hv⟩ := ht.1 t hmem
  have hc := prescription_nonempty T σ
  have hd := prescription_nonempty S τ
  have h₁ := (given_product_fst hc hd _).trans_le (test_hit_tail h hu ha hb hx σ hT)
  rcases t with ⟨U,Z|z⟩
  · have h₂ := (given_product_snd hc hd _).trans_le (test_hit_tail h hu ha hb' (Z := Z) hv τ hS)
    rw [two_mul]
    exact given_union_two (hc.product hd) h₁ h₂
  · apply le_trans _ (le_mul_of_one_le_left (rate_nonneg q) (by norm_num : (1:ℝ) ≤ 2))
    apply le_trans _ h₁
    exact given_mono_on (hc.product hd) fun _ _ he => he.elim id False.elim

theorem j3_block (h : Scale q (Fintype.card P)) (hu : q ≤ 1 / 1024)
    (ha : A.card ≤ blockCap q) (hb : B ≤ 2 * q ^ 1000 * Fintype.card P)
    (hb' : B' ≤ 2 * q ^ 1000 * Fintype.card P) (ht : GraphZ3 o s B B' tests)
    (σ : P ≃ X) (τ : P ≃ V) (hT : T.card ≤ 3) (hS : S.card ≤ 3) :
    (given (prescription T σ ×ˢ prescription S τ)).real (j3Failure A q tests) ≤
      A.card * (s ^ o * (2 * rate q)) := by
  let E := fun p : P => {z : (P ≃ X) × (P ≃ V) |
    ∃ t ∈ incident tests (z.1 p), z ∈ testHits A q t}
  have hd := prescription_nonempty S τ
  apply given_union_bound ((prescription_nonempty _ _).product hd) _ A E
  · rintro z ⟨t,hm,⟨x,hx⟩,he⟩
    obtain ⟨hx',ha'⟩ := Finset.mem_inter.mp hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha'
    exact ⟨p,hp,t,Finset.mem_filter.mpr ⟨hm,.inl hx'⟩,he⟩
  intro p _
  apply given_product_reveal T {p} σ hd
  intro ρ _
  rw [Finset.union_comm, Finset.singleton_union]
  have hc := (prescription_nonempty (insert p T) ρ).product hd
  let W := incident tests (ρ p)
  have hw : (W.card : ℝ) ≤ s ^ o := ht.2 _
  have ht' := (Finset.card_insert_le p T).trans (room_for_one h.1 h.2.1 hT)
  have hs' := (Nat.le_succ _).trans (room_for_one h.1 h.2.1 hS)
  let F := {z | ∃ t ∈ W, z ∈ testHits A q t}
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (rate_nonneg q)))
  apply le_trans _ (given_union_bound hc F W (testHits A q) (fun _ he => he)
    (fun t hm => j3_single h hu ha hb hb' ht ρ τ ht' hs' t (Finset.mem_filter.mp hm).1))
  apply given_mono_on hc
  rintro z hz ⟨t,hm,he⟩
  have heq := mem_prescription.mp (Finset.mem_product.mp hz).1 p (Finset.mem_insert_self _ _)
  rw [heq] at hm
  exact ⟨t,hm,he⟩

end Papers.Paper01.Blocks
