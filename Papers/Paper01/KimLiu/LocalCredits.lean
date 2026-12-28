module

public import Papers.Paper01.KimLiu.TestLists
public import Papers.Paper01.KimLiu.ReachSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared


open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

variable {v z : ℝ}

variable [Nonempty I] [DecidableRel H.Adj] {E : Finset V}
  {L : (V → I) → V → Finset I} {key : V → V} {x y z' : V} {e : ℝ}

/-- Obtain simultaneous estimates on different parts of the guest by
    padding each local function by zero outside its own part. -/
theorem local_tests {J : Type} [Fintype J] (hd : H.maxDegree ≤ d)
    (A : J → Finset V) (f : J → V → (V → I) → ℝ)
    (hf : ∀ j, ∀ x ∈ A j, Reads (reach H {x} 2) (f j x))
    (hu : ∀ j, ∀ x ∈ A j, ∀ σ, f j x σ ∈ Set.Icc (0:ℝ) 1)
    (he : 0 ≤ e)
    (hk : (Fintype.card J:ℝ)*(Fintype.card V*((d:ℝ)+1)^4) ≤ e^2) :
    ∃ σ, ∀ j, |(∑ x ∈ A j, f j x σ) - (∑ x ∈ A j, (equip _).avg (f j x))| ≤ e := by
  let g (j : J) (x : V) (σ : V → I) := if x ∈ A j then f j x σ else 0
  have hb (x : V) (_ : x ∈ Finset.univ) : (reach H {x} 4).card ≤ (d+1)^4 := by
    simpa using reach_card hd {x} 4
  obtain ⟨σ,hσ⟩ := local_sample I Finset.univ g hb
    (D := fun x => reach H {x} 2)
    (fun x _ y _ h => reach_disjoint (t := 2) (r := 2) h)
    (fun j _ x _ u v hx => by
      by_cases h : x ∈ A j
      · simpa [g,h] using hf j x h u v hx
      simp [g,h])
    (fun j _ x _ σ => by
      by_cases h : x ∈ A j
      · simpa [g,h] using hu j x h σ
      simp [g,h])
    he (by simpa only [Finset.card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hk)
  refine ⟨σ,fun j => ?_⟩
  have ha (x : V) : (equip _).avg (g j x) =
      if x ∈ A j then (equip _).avg (f j x) else 0 := by
    by_cases h : x ∈ A j
    · simp [g,h]
    simp [g,h,Law.avg_const]
  have h := hσ j (Finset.mem_univ _)
  simp_rw [ha] at h
  have hm : Finset.univ.filter (· ∈ A j) = A j := by ext; simp
  simpa only [g,← Finset.sum_filter,hm] using h

theorem avg_seed (x : V) (i : I) :
    (equip (V → I)).avg (fun σ => flag (σ x = i)) = 1/(Fintype.card I:ℝ) := by
  rw [equip_coordinate x (fun j => flag (j = i))]
  simp [equip_avg,flag]

def sampleCost (n k d : ℕ) : ℝ := ((2:ℝ)^k+k)*(n*((d:ℝ)+1)^4)

/-- The very same colors balance Y and provide credit on every small cut. -/
theorem choose_seeds (c : ClusterRange d (Fintype.card I) m δ)
    (hd : H.maxDegree ≤ d) (hl : TestLists H X P E L d m)
    (hkey : ∀ x ∈ Y, key x ∈ reach H {x} 2)
    (hloc : ∀ x ∈ X, ∀ σ τ, (∀ y ∈ reach H {x} 2, σ y = τ y) → L σ x = L τ x)
    (he : 0 ≤ e) (hk : sampleCost (Fintype.card V) (Fintype.card I) d ≤ e^2) :
    ∃ σ, (∀ i, |(population Y (fun y => σ (key y)) {i}:ℝ) -
        (Y.card:ℝ)/Fintype.card I| ≤ e) ∧
      ∀ T : Finset I, T.Nonempty → T.card ≤ d*m →
        X.card*((T.card:ℝ)/Fintype.card I - δ) + P.card*quotaBonus d - E.card
          ≤ (∑ x ∈ X, credit H X L m T x σ) + e := by
  let A : (Finset I ⊕ I) → Finset V := Sum.elim (fun _ => X) (fun _ => Y)
  let f : (Finset I ⊕ I) → V → (V → I) → ℝ :=
    Sum.elim (credit H X L m) (fun i x σ => flag (σ (key x) = i))
  have hf : ∀ j, ∀ x ∈ A j, Reads (reach H {x} 2) (f j x) := by
    rintro (T|i) x hx σ τ h
    · change credit H X L m T x σ = credit H X L m T x τ
      unfold credit
      rw [hloc x hx σ τ h]
    change flag (σ (key x) = i) = flag (τ (key x) = i)
    rw [h _ (hkey x hx)]
  have hu : ∀ j, ∀ x ∈ A j, ∀ σ, f j x σ ∈ Set.Icc (0:ℝ) 1 := by
    rintro (T|i) x _ σ
    · exact quota_unit (Finset.card_pos.mpr (Finset.insert_nonempty _ _)) c.pos _
    exact ⟨flag_nonneg _,flag_le_one _⟩
  obtain ⟨σ,hσ⟩ := local_tests hd A f hf hu he
    (by simpa [Fintype.card_sum,Fintype.card_finset,sampleCost] using hk)
  refine ⟨σ,fun i => ?_,fun T ht ht' => ?_⟩
  · have hh := hσ (.inr i)
    change |(∑ x ∈ Y, flag (σ (key x) = i)) - (∑ x ∈ Y,
      (equip _).avg (fun τ : V → I => flag (τ (key x) = i)))| ≤ e at hh
    simp_rw [avg_seed] at hh
    rw [count_flags,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
    simpa only [population,Finset.mem_singleton] using hh
  apply (hl.total c ht ht').trans
  exact neg_le_sub_iff_le_add.mp (abs_le.mp (hσ (.inl T))).1

end Papers.Paper01.KimLiu
