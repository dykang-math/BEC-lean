module

public import Papers.Shared.Probability.LawMixture

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {I V : Type*} [Fintype I] [Fintype V] {m : ℕ} {b : ℕ → ℝ}

theorem step_mix {p : Law I} {q : I → Law (Fin m → V)}
    (hq : ∀ i, StepBound (q i) id b) :
    StepBound (p.mix q) id b := by
  rw [step_iff]
  intro i hi y x
  rw [Law.mix_prob, Law.mix_prob, ← p.avg_mul]
  exact p.avg_mono (fun z _ => step_iff.mp (hq z) i hi y x)

def prepend (v : V) (w : Fin m → V) : Fin (m+1) → V := Fin.cons v w

omit [Fintype V] in
theorem earlier_prepend {v : V} {w : Fin m → V} {y : Fin (m+1) → V} {i : Fin m} :
    Earlier i.succ (prepend v w) y ↔
      v = y 0 ∧ Earlier i w (fun j => y j.succ) := by
  constructor
  · intro h
    exact ⟨h 0 (Fin.succ_pos i),fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  rintro ⟨h,hh⟩ j
  refine Fin.cases (fun _ => h) (fun k hk => hh k (Fin.succ_lt_succ_iff.mp hk)) j

def firstThen (p : Law I) (v : I → V) (q : I → Law (Fin m → V)) :=
  p.mix fun a => (q a).push (prepend (v a))

theorem firstThen_prob (p : Law I) (v : I → V) (q : I → Law (Fin m → V))
    (E : (Fin (m+1) → V) → Prop) :
    (firstThen p v q).prob E = p.avg fun i => (q i).prob fun w => E (prepend (v i) w) := by
  simp only [firstThen, Law.mix_prob, Law.push_prob]

/-- The first choice and extra latent data are sampled together. Only the
observable prefix is conditioned on when checking the next-choice bound. -/
theorem step_firstThen {p : Law I} {v : I → V} {q : I → Law (Fin m → V)}
    (hp : ∀ x, p.prob (fun i => v i = x) ≤ b (m+1)) (hq : ∀ i, StepBound (q i) id b) :
    StepBound (firstThen p v q) id b := by
  rw [step_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro _ y x
    have h0 (w : Fin (m+1) → V) : Earlier 0 w y :=
      fun j hj => False.elim ((Fin.not_lt_zero j) hj)
    simp only [id_eq,h0,and_true,firstThen_prob,prepend,Fin.cons_zero]
    simp only [Law.prob,Law.avg_const,show flag True = 1 by simp [flag],mul_one]
    exact hp x
  intro hj y x
  have he : remain j.succ = remain j := Nat.succ_sub_succ_eq_sub _ _
  rw [he] at hj ⊢
  rw [firstThen_prob,firstThen_prob,← p.avg_mul]
  apply p.avg_mono
  intro z _
  simp only [id_eq,earlier_prepend,show ∀ w : Fin m → V,
    prepend (v z) w j.succ = w j from fun _ => rfl]
  by_cases hz : v z = y 0
  · simp only [hz, true_and]
    exact step_iff.mp (hq z) j hj (fun k => y k.succ) x
  simp [hz,Law.prob,flag,Law.avg_const]

end Papers.Shared.Draws
