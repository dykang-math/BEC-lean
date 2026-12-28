module

public import Papers.Paper01.KimLiu.Absorption

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {Q : Finset (Marked W)} {b' : Marked W} {D' F : Finset W} {x y : W}

/-- Tile the residual set almost perfectly and exchange just enough centers
    to cover its remainder, without requiring any edges between the batches. -/
theorem Supply.factor [Fintype W] (ht : 0 < t) (hu : B.card = t*N)
    (s : Supply G B t N e Q) : Factor G B t N := by
  have hn := s.small
  let U := B \ taken Q
  have hm : U.card = t*(N-Q.card) := by
    rw [Finset.card_sdiff_of_subset s.fleet.subset,hu,s.fleet.size,Nat.mul_sub]
  obtain ⟨S,hs,k,hk,hl,he⟩ := almost_factor (by omega : 0 < N-Q.card) ht hm
    (fun x hx => s.degree x (Finset.mem_sdiff.mp hx).1)
  let A := U \ S
  have ha : A.card = (N-Q.card-k)*t := by
    rw [Finset.card_sdiff_of_subset hs,hm,hk.size,Nat.sub_mul,mul_comm t]
  have hac : A.card ≤ t^2*e := by
    rw [ha,mul_comm,sq,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hab : A ⊆ U := Finset.sdiff_subset
  have had : Disjoint (taken Q) U := Finset.sdiff_disjoint.symm
  have hfit : Compatible G B Q t A.card :=
    fun v hv T hT ht' => hac.trans (s.ready _ hv _ hT ht')
  have hres := absorb ht s.fleet hfit (hab.trans Finset.sdiff_subset)
    (had.mono_right hab) (Finset.empty_subset B) (by simp) (by simpa)
    (by simp) (by simpa using ha : A.card + (∅ : Finset W).card = (N-Q.card-k)*t)
  rw [Finset.union_empty] at hres
  have hall := hres.add ht hk (Finset.disjoint_union_left.mpr
    ⟨had.mono_right hs,Finset.sdiff_disjoint⟩)
  rw [Finset.union_assoc,Finset.sdiff_union_of_subset hs,
    Finset.union_sdiff_of_subset s.fleet.subset,
    show Q.card + (N - Q.card - k) + k = N by omega] at hall
  exact hall.factor

theorem interior : Interior := by
  intro t Z ht hZ
  obtain ⟨C,hC⟩ := exchange_supply ht hZ
  refine ⟨C,?_⟩
  intro W _ G _ B N h z hh hi hz hc hd hr
  obtain ⟨Q,e,s⟩ := hC W G B N h z hh hi hz hc hd hr
  exact s.factor (by omega) hc

/-- The small-flexible-set case of the bounded-degree embedding theorem. -/
theorem few (d : ℕ) (hd : 2 ≤ d) : Few d :=
  few_of_interior interior hd

end Papers.Paper01.KimLiu
