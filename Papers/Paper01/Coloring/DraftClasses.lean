module

public import Papers.Paper01.Coloring.PotentialStart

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

/-- Tests at half the final allowance leave room for a last vertex. -/
def overHalf (s : ℝ) (w : Watch H V) (X : Finset H) (x : V) :=
  level s/2 < ((X ∩ w.nbr x).card : ℝ)

def halfCount (s : ℝ) (w : Watch H V) (D : J → Finset H) (x : V) :=
  (Finset.univ.filter fun j => overHalf s w (D j) x).card

structure AtHalf (s K : ℝ) (w : Watch H V) (X : Finset H) : Prop where
  tests : ∀ Z ∈ w.tests, ((X ∩ Z).card:ℝ) ≤ level s/2
  few : ((Finset.univ.filter (overHalf s w X)).card:ℝ) ≤ (s^8)⁻¹*K

structure Draft (s K : ℝ) (P : SimpleGraph H) (W : Finset H) (w : Watch H V)
    (m : ℕ) (D : J → Finset H) : Prop extends Groups P W m D where
  checked : ∀ i, AtHalf s K w (D i)

omit [Fintype H] [DecidableRel P.Adj] in
theorem draft_nil (P : SimpleGraph H) (W : Finset H) (w : Watch H V) (s K : ℝ) (m : ℕ) :
    Draft s K P W w m (fun _ : Fin 0 => ∅) :=
  ⟨⟨fun i => i.elim0,fun i => i.elim0,fun _ i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩

omit [Fintype H] [DecidableRel P.Adj] in
theorem Draft.cons (hd : Draft s K P (W \ X₀) w m D₀) (hm : X₀.card = m)
    (hx : X₀ ⊆ W) (hf : ∀ x ∈ X₀, ∀ y ∈ X₀, ¬ P.Adj x y) (hc : AtHalf s K w X₀) :
    Draft s K P W w m (prepend X₀ D₀) := by
  refine ⟨⟨Fin.cases hm (fun i => hd.size i),
    Fin.cases hx (fun i => (hd.mem i).trans Finset.sdiff_subset),?_,
    Fin.cases hf (fun i => hd.free i)⟩,Fin.cases hc (fun i => hd.checked i)⟩
  intro x i j
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases (fun _ _ => rfl)
      (fun b h₁ h₂ => ((Finset.mem_sdiff.mp (hd.mem b h₂)).2 h₁).elim) j
  exact Fin.cases (fun h₁ h₂ => ((Finset.mem_sdiff.mp (hd.mem a h₁)).2 h₂).elim)
    (fun b h₁ h₂ => congrArg Fin.succ (hd.unique h₁ h₂)) j

omit [Fintype H] [DecidableRel P.Adj] in
theorem Draft.add_draw {y : Fin m → H} (hy : Clean P W y)
    (hp : w.passes s K y) (hd : Draft s K P (W \ Finset.univ.image y) w m D₀) :
    Draft s K P W w m (prepend (Finset.univ.image y) D₀) := by
  apply hd.cons
  · rw [Finset.card_image_of_injective _ hy.inj,Finset.card_univ,Fintype.card_fin]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hy.mem i
  · intro x hx z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact hy.free i j
  exact ⟨fun _ hz => le_of_not_gt (hp.1 _ hz),hp.2.1⟩

omit [Fintype H] in
theorem half_step (u : V → ℕ) (w : Watch H V) (s : ℝ) (D : Fin j → Finset H)
    (y : Fin m → H) (x : V) :
    u x + halfCount s w (prepend (Finset.univ.image y) D) x =
      tally u (w.failures s y) x + halfCount s w D x := by
  have hx : x ∈ w.failures s y ↔ overHalf s w (Finset.univ.image y) x :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
  rw [halfCount,halfCount,Finset.card_filter,Fin.sum_univ_succ,Finset.card_filter]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,tally,hx]
  split <;> omega

omit [Fintype H] [DecidableRel P.Adj] in
theorem Groups.total (h : Groups P W m Y') :
    (Finset.univ.biUnion Y').card = m * Fintype.card J ∧ Finset.univ.biUnion Y' ⊆ W := by
  constructor
  · rw [Finset.card_biUnion (fun i _ j _ hn => Finset.disjoint_left.mpr
      (fun _ hi hj => hn (h.unique hi hj))),Finset.sum_const_nat (fun i _ => h.size i),
      Finset.card_univ,mul_comm]
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  exact h.mem i hi

end Papers.Paper01.Coloring
