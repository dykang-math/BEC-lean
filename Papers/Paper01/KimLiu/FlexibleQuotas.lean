module

public import Papers.Shared.GraphTheory.HajnalSzemeredi
public import Papers.Paper01.KimLiu.Flexible
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The primary parts have labels `some i`; the last part is `none`. -/
def cell {V J : Type} [Fintype V] (c : V → J) (i : J) : Finset V :=
  Finset.univ.filter fun x => c x = i

def quota {I : Type} (t : ℕ) : Option I → ℕ
  | some _ => 1
  | none => t

def Meets {V W I : Type} [Fintype V] [Fintype W] (c : W → Option I)
    (t m N : ℕ) (l : V → Option I) : Prop :=
  ∀ i, quota t i = 1 → min m (cell c i).card ≤ N + (cell l i).card

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I] {H : SimpleGraph V}
  {G : SimpleGraph W} {d t n N : ℕ} {c : W → Option I}

variable {J : Type}

theorem mem_cell {f : V → J} {i : J} {x : V} :
    x ∈ cell f i ↔ f x = i := by simp [cell]

theorem cell_sum [Fintype J] (f : V → J) :
    ∑ i, (cell f i).card = Fintype.card V := by
  simp only [cell,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem quota_sum (t : ℕ) :
    ∑ i : Option I, quota t i = Fintype.card I + t := by
  rw [Fintype.sum_option]
  simp [quota,add_comm]

/-- If a second class were too small, the other classes could not make up
the deficit, even if all of them attained the upper size. -/
theorem second_size {r : ℕ} (hr : 0 < r) (f : V → Fin r)
    (he : ∀ i j, (cell f i).card ≤ (cell f j).card + 1)
    (hv : Fintype.card V + r*N = n)
    {j₀ j : Fin r} (hle : (cell f j₀).card ≤ (cell f j).card) (hne : j ≠ j₀) :
    (n+1)/r ≤ N + (cell f j).card := by
  let a i := (cell f i).card
  have hl : ∑ i, (a i + (if i = j then 1 else 0) + (if i = j₀ then 1 else 0))
      ≤ ∑ _ : Fin r, (a j+1) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = j
    · simp only [hi, hne, ↓reduceIte, add_zero, le_refl]
    by_cases hk : i = j₀
    · simpa only [hi,hk,Ne.symm hne,↓reduceIte,add_zero, Nat.add_le_add_iff_right] using hle
    simpa only [hi,hk,↓reduceIte,add_zero] using he i j
  simp only [a,Finset.sum_add_distrib,cell_sum,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hl
  rw [mul_one] at hl
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hr, mul_comm, Nat.succ_eq_add_one, add_assoc, mul_add, mul_add,mul_one]
  omega

theorem choose_assignment (ht : 1 ≤ t) (hc : Fintype.card I + t = d+1)
    (hv : Fintype.card V + (d+1)*N = Fintype.card W) (c : W → Option I)
    (f : V → Fin (d+1)) (he : ∀ i j, (cell f i).card ≤ (cell f j).card + 1) :
    ∃ e : Option I ↪ Fin (d+1), ∀ i, quota t i = 1 →
      min ((Fintype.card W + 1)/(d+1)) (cell c i).card ≤ N + (cell f (e i)).card := by
  obtain ⟨j₀,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => (cell f j).card) Finset.univ_nonempty
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image Finset.univ
    (fun i => (cell c i).card) Finset.univ_nonempty
  let z := if t = 1 then u else none
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option I) ≤ Fintype.card (Fin (d+1)) by
      rw [Fintype.card_option,Fintype.card_fin]; omega)
  let e := a.trans (Equiv.swap (a z) j₀).toEmbedding
  have hz : e z = j₀ := Equiv.swap_apply_left _ _
  refine ⟨e,fun i hi => ?_⟩
  by_cases h : i = z
  · subst i
    have ht' : t = 1 := by
      by_contra hn
      simp [z,hn,quota] at hi
    rw [hz, show z = u by simp [z,ht']]
    have hmin := Finset.sum_le_sum (s := Finset.univ) hu
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,smul_eq_mul,cell_sum,
      show Fintype.card I + 1 = d + 1 by omega] at hmin
    have hs : Fintype.card V < (d+1)*((cell f j₀).card+1) := by
      have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => he j j₀)
        ⟨j₀,Finset.mem_univ _,Nat.lt_succ_self _⟩
      rwa [cell_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
    apply (min_le_right _ _).trans
    apply Nat.le_of_lt_succ
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ d+1)
    rw [Nat.succ_eq_add_one,add_assoc,mul_add]
    omega
  · exact (min_le_left _ _).trans
      (second_size (by omega) f he hv (hj _ (Finset.mem_univ _))
        (fun hh => h (e.injective (hh.trans hz.symm))))

end Papers.Paper01.KimLiu
