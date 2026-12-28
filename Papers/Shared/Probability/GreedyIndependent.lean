module

public import Papers.Shared.Probability.BiasedDraw
public import Papers.Shared.Probability.ManageDraw
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W : Finset V} {m : ℕ} {K D A : ℝ} {b : ℕ → ℝ}

omit [DecidableRel G.Adj] in
theorem Clean.valid_point {w : Fin m → V} (h : Clean G W w) (hm : m ≤ 2) :
    Valid G W b (Law.point w) := by
  refine ⟨?_,?_⟩
  · intro y hy
    by_cases he : y = w
    · rwa [he]
    simp [Law.point,he] at hy
  intro i hi
  unfold remain at hi
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem clean_single {x : V} (hx : x ∈ W) : Clean G W (fun _ : Fin 1 => x) :=
  ⟨fun _ => hx,fun _ _ _ => Subsingleton.elim ..,fun _ _ => G.loopless.irrefl _⟩

theorem clean_pair {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hn : x ≠ y) (h : ¬ G.Adj x y) :
    Clean G W (prepend x (fun _ : Fin 1 => y)) :=
  (clean_single (G := G) (Finset.mem_sdiff.mpr ⟨hy,mt mem_zone.mp (not_or.mpr
    ⟨hn.symm,h⟩)⟩)).cons hx (Finset.Subset.refl _)

theorem valid_flat {q : ↥W → Law (Fin m → V)} (hp : 0 < K) (hw : 0 < W.card)
    (hn : ((m:ℝ)+1)*K ≤ 4*W.card)
    (hq : ∀ i, Valid G (W \ zone G i.val) (fun j => 4/((j:ℝ)*K)) (q i)) :
    Valid G W (fun j => 4/((j:ℝ)*K)) (firstThen (flat hw) Subtype.val q) := by
  apply valid_firstThen _ _ _ hq (fun i => i.property)
  intro x
  rw [Nat.cast_add,Nat.cast_one]
  by_cases hx : x ∈ W
  · rw [flat_point hw hx,inv_eq_one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rwa [one_mul])
  rw [(flat hw).prob_of_none (E := fun i => i.val = x) (fun i _ hh => hx (hh ▸ (show i.val ∈ W from i.property)))]
  positivity

/-- Greedy sampling until two places remain. The last two choices may be
deterministic. A is the minimum size of the pool at that point. -/
theorem greedy_valid (hp : 0 < K) (hd : K ≤ D) (ha : K/2 ≤ A)
    (hc : (G.cliqueNum:ℝ) < A) (hz : ∀ x ∈ W, ((zone G x).card:ℝ) ≤ D)
    (hw : 0 < W.card) (hl : ((m:ℝ)-2)*D + A ≤ W.card) :
    ∃ p : Law (Fin m → V), Valid G W (fun j => 4/((j:ℝ)*K)) p := by
  induction m generalizing W with
  | zero =>
    have h : Clean G W (fun i : Fin 0 => i.elim0) :=
      ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    exact ⟨_,h.valid_point (by decide)⟩
  | succ m ih =>
    by_cases he : m = 0
    · subst m
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hw
      exact ⟨_,(clean_single (G := G) hx).valid_point (by decide)⟩
    by_cases he' : m = 1
    · subst m
      have hn : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra! h
        have hh : G.IsClique ↑W := fun x hx y hy hxy => h x hx y hy hxy
        have hb := (Nat.cast_le (α := ℝ)).mpr hh.card_le_cliqueNum
        norm_num at hl
        linarith
      obtain ⟨x,hx,y,hy,hxy,hh⟩ := hn
      exact ⟨_,(clean_pair hx hy hxy hh).valid_point (by decide)⟩
    have hm : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    rw [Nat.cast_add,Nat.cast_one] at hl
    have hS (x : ↥W) : ∃ p : Law (Fin m → V),
        Valid G (W \ zone G x.val) (fun j => 4/((j:ℝ)*K)) p := by
      have hh := (Nat.cast_le (α := ℝ)).mpr
        (Finset.card_le_card_sdiff_add_card (s := W) (t := zone G x.val))
      rw [Nat.cast_add] at hh
      have h₁ : ((m:ℝ)-2)*D + A ≤ (W \ zone G x.val).card := by
        linarith only [hl,hh,hz x x.property]
      exact ih (fun y hy => hz y (Finset.mem_sdiff.mp hy).1)
        (Nat.cast_pos.mp ((add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hm)
          (hp.le.trans hd)) (by linarith : 0 < A)).trans_le h₁)) h₁
    choose q hq using hS
    refine ⟨_,valid_flat hp hw ?_ hq⟩
    linarith only [hp,hl,ha,mul_le_mul_of_nonneg_left hd (show 0 ≤ (m:ℝ)-1 by linarith),
      mul_le_mul_of_nonneg_right hm hp.le]

end Papers.Shared.Draws
