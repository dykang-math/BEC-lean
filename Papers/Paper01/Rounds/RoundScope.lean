module

public import Papers.Paper01.Rounds.Estimates
public import Papers.Shared.Probability.CoordinateScope

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
  {A : Type*} {T : Finset A} {a : A → ℝ} {U : A → Finset I}
  {J : I → ℝ} {r : ℕ} {q b : ℝ}

open Shared.FiniteWeights

def zone (D : Network I) (S : Finset I) := S.biUnion D.near

def radius (D : Network I) (S : Finset I) := zone D (zone D (zone D S))

theorem near_zone (hi : i ∈ S) (D : Network I) : D.near i ⊆ zone D S :=
  fun _ hk => Finset.mem_biUnion.mpr ⟨i,hi,hk⟩

theorem zone_sub (D : Network I) (S : Finset I) : S ⊆ zone D S :=
  fun i hi => near_zone hi D (D.self i)

theorem radius_sub (D : Network I) (S : Finset I) : S ⊆ radius D S :=
  (zone_sub D S).trans ((zone_sub D _).trans (zone_sub D _))

theorem radius_reverse (hk : k ∈ radius D S) : ∃ i ∈ S, i ∈ radius D {k} := by
  obtain ⟨i₂,h₂,e₂⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨i₁,h₁,e₁⟩ := Finset.mem_biUnion.mp h₂
  obtain ⟨i,hi,e⟩ := Finset.mem_biUnion.mp h₁
  exact ⟨i,hi,near_zone (near_zone (near_zone (Finset.mem_singleton_self k) D
    (D.symm e₂)) D (D.symm e₁)) D (D.symm e)⟩

def Scoped (D : Network I) (S : Finset I) (Φ : (I → Bool) → ℝ) :=
  ∀ x y, (∀ k ∈ radius D S, x k = y k) → Φ x = Φ y

theorem wins_local (he : ∀ k ∈ radius D S, x k = y k) (hi : i ∈ zone D (zone D S)) :
    wins D x i ↔ wins D y i :=
  wins_congr fun k hk => he k (near_zone hi D hk)

theorem quiet_local (he : ∀ k ∈ radius D S, x k = y k) {U : Finset I}
    (hu : U ⊆ zone D (zone D S)) : quiet D U x ↔ quiet D U y :=
  forall_congr' fun _ => forall_congr' fun hi => not_congr (wins_local he (hu hi))

variable [Fintype I]

theorem after_local (he : ∀ k ∈ radius D S, x k = y k) (hi : i ∈ zone D S)
    (J w : I → ℝ) (p : Bias I) (r : ℕ) :
    after D J w p r x i = after D J w p r y i := by
  unfold after forecast addChosen chosen renew
  rw [wins_local he (zone_sub D _ hi),quiet_local he (near_zone hi D)]

theorem Trim.scoped {R : I → Finset I} (ht : Trim D w S R q) (p : Bias I) :
    Scoped D S (proxy D w p S R) := by
  intro x y he
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs := (ht.sub i hi).trans (near_zone (zone_sub D S hi) D)
  unfold majorant
  rw [quiet_local he hs]

theorem scoped_projected (hu : ∀ j ∈ T, a j ≠ 0 → U j ⊆ zone D S)
    (J w : I → ℝ) (p : Bias I) (r : ℕ) :
    Scoped D S (fun x => projected T U a (after D J w p r x)) := by
  intro x y he
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : a j = 0
  · rw [h, zero_mul, zero_mul]
  exact congrArg (a j * ·) (Finset.sum_congr rfl fun i hi =>
    after_local he (hu j hj h hi) J w p r)

theorem scoped_remaining (hu : ∀ j ∈ T, U j ⊆ zone D S)
    (a : A → ℝ) (J w : I → ℝ) (p : Bias I) (r : ℕ) :
    Scoped D S (fun x => remaining T U a (after D J w p r x)) := by
  intro x y he
  refine Finset.sum_congr rfl fun j hj => ?_
  have hh := Finset.sum_congr (s₁ := U j) rfl
    (fun i hi => after_local he (hu j hj hi) J w p r)
  unfold margin
  rw [hh]

theorem Scoped.deviation_on {Φ : (I → Bool) → ℝ} (h : Scoped D S Φ) (p : Bias I) (q : ℝ) :
    Hits.On (Draws.coordinate (fun _ : I => Bool)) (radius D S) (deviation p q Φ) :=
  Draws.on_fixed fun x y he hx => by
    show q^2 < |Φ y - p.avg Φ|
    rw [← h x y he]
    exact hx

end Papers.Paper01.Rounds
