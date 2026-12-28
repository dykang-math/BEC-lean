module

public import Papers.Paper01.Coloring.OpenSeats

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

variable {p r j q : ℕ} {X₀ : Finset H} {D₀ : Fin j → Finset H}
  {u : V → ℕ} {v : H × H → ℕ}

open Papers.Shared.Reserve

def mainPool (W : Finset H) (D : J → Finset H) (X : Finset H) :=
  unusedPool W D \ X

/-- The same classes and reserve work for every possible leftover set. -/
structure ReservedClasses (s K : ℝ) (P : SimpleGraph H) [DecidableRel P.Adj] (W : Finset H)
    (w : Watch H V) (ℓ r : ℕ) (D : J → Finset H) (X : Finset H) : Prop
    extends Draft s K P W w (ℓ-1) D where
  limited : ∀ x, (halfCount s w D x:ℝ) ≤ (s^8)⁻¹*K
  flexible : Flexible (fun i => openSeat P (unusedPool W D) (D i)) (unusedPool W D) X (ℓ*r)

variable {D : Fin p → Finset H}

theorem ReservedClasses.left (h : ReservedClasses s K P W w ℓ r D X₀)
    (hw : W.card = ℓ*k) (hl : 3 ≤ ℓ) (hp : p ≤ k) (ht : ℓ*r ≤ p) :
    (mainPool W D X₀).card = ℓ*(k-p+r) := by
  have hh := Finset.card_sdiff_add_card_eq_card h.flexible.1
  rw [h.flexible.2.1,Fintype.card_fin] at hh
  have he := h.toDraft.unused
  rw [hw,Nat.sub_mul,Nat.one_mul] at he
  rw [Nat.mul_add,Nat.mul_sub,mainPool]
  have := Nat.mul_le_mul_right p (show 1 ≤ ℓ by omega)
  rw [Nat.one_mul] at this
  have := Nat.mul_le_mul_left ℓ hp
  omega

theorem Ground.prepare (h : Ground s K P W w ℓ k R) (hq : Quotas k p r R) (hl : 3 ≤ ℓ) :
    ∃ (D : Fin p → Finset H) (X : Finset H), ReservedClasses s K P W w ℓ r D X ∧
      mainPool W D X ⊆ W ∧ (mainPool W D X).card = ℓ*(k-p+r) := by
  obtain ⟨D,hd,hx,hz⟩ := h.draw_reserve hq hl
  obtain ⟨_,ht,hu,hp,_⟩ := hq.facts hl h.length
  have hh : ℓ*r ≤ p := by exact_mod_cast (ht.trans_le hu).le
  let S := unusedPool W D
  let C := fun i => openSeat P S (D i)
  obtain ⟨X,hX⟩ := reserve_inside C (t := ℓ*r) (S := S)
    (by rw [Fintype.card_fin]; exact hh) (fun _ => Finset.sdiff_subset)
    (fun i => by rw [Fintype.card_fin]; exact h.enough_seats hq hl hd i)
    (fun _ h₁ _ h₂ => seats_overlap hz h₁ h₂)
  have hf : ReservedClasses s K P W w ℓ r D X := ⟨hd,hx,hX⟩
  exact ⟨D,X,hf,Finset.sdiff_subset.trans Finset.sdiff_subset,
    hf.left h.pool hl (by omega) hh⟩

end Papers.Paper01.Coloring
