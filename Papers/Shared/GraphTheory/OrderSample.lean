module

public import Papers.Shared.GraphTheory.OrderLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

open Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {R : SimpleGraph I}
  {X S : Finset V} {T : Finset I} {L : V → Finset I} {r : V → ℕ}
  {x y : V} {m d h k D : ℕ} {a e : ℝ} {c : V → Fin (d+1)}

theorem tie_bound (hd : G.maxDegree ≤ d) (D : ℕ) (x : V) :
    (equip (V → Fin (D+1))).prob (fun σ => ∃ y ∈ G.neighborFinset x, σ x = σ y)
      ≤ d / ((D:ℝ)+1) := by
  apply (Law.prob_exists (equip (V → Fin (D+1))) (G.neighborFinset x) (fun y σ => σ x = σ y)).trans
  rw [Finset.sum_congr rfl (fun y hy => equip_tie (Fin (D+1))
    ((G.mem_neighborFinset _ _).mp hy).ne),Finset.sum_const,nsmul_eq_mul,
    Fintype.card_fin,Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ((G.degree_le_maxDegree x).trans hd : (G.neighborFinset x).card ≤ d))
    (by positivity)

theorem level_chance (hd : G.maxDegree ≤ d) (c : V → Fin (d+1)) (D : ℕ)
    (hs : RankShare (group G X x).card m k a) :
    a ≤ (equip (V → Fin (D+1))).avg (fun σ =>
      flag ((before G X (level c σ) x).card*m < k)) + d/((D:ℝ)+1) := by
  let p := equip (V → Fin (D+1))
  let E := fun (σ : V → Fin (D+1)) => (before G X (level c σ) x).card*m < k
  let F := fun (σ : V → Fin (D+1)) => ∃ y ∈ G.neighborFinset x, σ x = σ y
  apply (hs.chance (Fin (D+1)) (Finset.mem_insert_self x _)).trans
  apply le_trans _ ((p.prob_union E F).trans (add_le_add_right (tie_bound hd D x) (p.prob E)))
  apply p.prob_mono
  intro σ _ he
  by_cases hf : F σ
  · exact Or.inr hf
  exact Or.inl (lt_of_le_of_lt (Nat.mul_le_mul_right _ (group_rank σ c hf)) he)

/-- Simultaneous rank lower bounds for every cluster subset. -/
theorem order_sample (hd : G.maxDegree ≤ d) (X : Finset V) (L : V → Finset I)
    (D m : ℕ) (u : Finset I → V → ℝ)
    (hu : ∀ T x, x ∈ X → RankShare (group G X x).card m (T ∩ L x).card (u T x))
    (he : 0 ≤ e) (hk : (2:ℝ)^Fintype.card I*(X.card*((d:ℝ)+1)^2) ≤ e^2) :
    ∃ r : V → ℕ, (∀ x, r x < (D+1)*(d+1)) ∧
      (∀ x y, G.Adj x y → r x ≠ r y) ∧
      ∀ T, ∑ x ∈ X, u T x ≤
        ((forced G X r L m T).card:ℝ) + e + X.card*(d/((D:ℝ)+1)) := by
  obtain ⟨c,_⟩ := Equitable.equitablyColorable_of_forall_degree_lt
    (G := G) (r := d+1) (by omega) (fun v => Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans hd))
  let f := fun (T : Finset I) x (σ : V → Fin (D+1)) =>
    flag ((before G X (level c σ) x).card*m < (T ∩ L x).card)
  obtain ⟨σ,hσ⟩ := local_sample (Fin (D+1)) Finset.univ f
    (A := X) (fun x _ => overlap_size hd x) (fun _ _ _ _ h => overlap_outside h)
    (fun _ _ x _ => before_reads G X x c _ _ _)
    (fun _ _ _ _ _ => ⟨flag_nonneg _,flag_le_one _⟩) he
    (by simpa [Fintype.card_finset] using hk)
  obtain ⟨h₁,h₂⟩ := level_schedule c (fun _ _ he => c.valid he) σ
  refine ⟨_,h₁,h₂,fun T => ?_⟩
  have h₃ : ∑ x ∈ X, f T x σ = ((forced G X (level c σ) L m T).card:ℝ) := count_flags _ _
  have h₄ := (abs_le.mp (hσ T (Finset.mem_univ _))).1
  have hh : ∑ x ∈ X, u T x ≤ ∑ x ∈ X, ((equip _).avg (f T x) + d/((D:ℝ)+1)) :=
    Finset.sum_le_sum fun x hx => level_chance hd c D (hu _ _ hx)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  rw [h₃] at h₄
  linarith only [hh,h₄]

end Papers.Shared.Balance
