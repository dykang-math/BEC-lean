module

public import Papers.Paper01.Coloring.MoveRare
import Mathlib.Tactic.Linarith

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


open Papers.Shared.DenseMatching

theorem Problem.pair_banned (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (hm : (Fintype.card I:ℝ) ≤ 3/2*k) (i) : 8*(col B i).card ≤ k := by
  have hb : β*L ≤ 1/32 := (mul_le_mul_of_nonneg_left
    (by simpa only [pow_one] using pow_le_pow_right₀ hs.one (by decide : 1 ≤ 8))
    hs.betaPos.le).trans hs.tiny
  have hu := (h.atColor i).trans (mul_le_mul_of_nonneg_left hc.mean hs.betaPos.le)
  have hh := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  exact_mod_cast (show (8:ℝ)*(col B i).card ≤ k by
    linarith only [hm,hu,hh,Nat.cast_nonneg (α := ℝ) k])

theorem Problem.peak_two (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β) (he : peak L n = 2) :
    Solvable s G Γ n T B := by
  obtain ⟨R,C,p⟩ := h.pool hc hs
  rcases p.pair_obstruction h hc hs.toReady he with h'|⟨hd,hw,⟨A,D,d,hcut,hd'⟩,i,hi,hi'⟩
  · exact h'
  have hz := (h.inflated_graph p.scale).pair_bounds p.scale.toSizeData
  obtain ⟨_,_,_,_,hz⟩ := hz
  have hx : Disjoint (C i) (vacant (popular L n)ᶜ C) :=
    Finset.disjoint_left.mpr fun x hxi hx' =>
      Finset.mem_compl.mp hx' (Finset.mem_biUnion.mpr ⟨i,hi,hxi⟩)
  have ho : Odd (C i).card := by rw [Nat.odd_iff]; omega
  obtain ⟨Y,hy,he',hb,hf,hp⟩ := repair_cut hcut p.scale.toSizeData.scale_pairs.1
    hd' hz hw hx ho (by omega) (h.pair_banned hc hs.toReady p.scale.many i)
  have ht (j : I) (_ : j ∈ (popular L n)ᶜ) : (n j:ℝ) ≤ level s := by
    have hh : n j ≤ 3 := by
      have := size_le_top n j
      have := (hc.peak_data hs.toReady).2.1
      omega
    exact (Nat.cast_le.mpr hh).trans (by norm_num; linarith [hs.level])
  obtain ⟨hr,hh⟩ := p.rare.move_short hi ht hy he' hb hf
  exact h.from_pairs hc hs.toReady he hd hr (by rw [hh]; exact hp)

end Papers.Paper01.Coloring
