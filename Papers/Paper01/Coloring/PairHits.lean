module

public import Papers.Paper01.Coloring.DraftClasses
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


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

variable {p r j q : ℕ} {X₀ : Finset H} {D₀ : Fin j → Finset H}
  {u : V → ℕ} {v : H × H → ℕ}

def clearPair (P : SimpleGraph H) [DecidableRel P.Adj] (X : Finset H) (z : H × H) :=
  Disjoint X (zone P z.1 ∪ zone P z.2)

def pairCount (P : SimpleGraph H) [DecidableRel P.Adj] (D : J → Finset H) (z : H × H) :=
  (Finset.univ.filter fun i => clearPair P (D i) z).card

theorem clear_draw {y : Fin m → H} {z : H × H} :
    clearPair P (Finset.univ.image y) z ↔ skips (zone P z.1 ∪ zone P z.2) y := by
  rw [clearPair,Finset.disjoint_left]
  constructor
  · exact fun h i => h (Finset.mem_image_of_mem y (Finset.mem_univ i))
  intro h x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact h i

theorem pair_step (v : H × H → ℕ) (D : Fin j → Finset H) (Y : Finset H) (z : H × H) :
    v z + pairCount P (prepend Y D) z =
      increase v (clearPair P Y) z + pairCount P D z := by
  rw [pairCount,pairCount,Finset.card_filter,Fin.sum_univ_succ,Finset.card_filter]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,increase]
  split <;> omega

def hitRisk (s R : ℝ) (p j : ℕ) (v : H × H → ℕ) :=
  potential (s^12)⁻¹ j (deficitScore (R^7)⁻¹ p j v)

theorem Ground.hit_step (h : Ground s K P W w ℓ k R)
    (hq : Quotas k p r R) (hl : 3 ≤ ℓ) (hS : S ⊆ W) (hw : ℓ*k ≤ S.card + ℓ*p)
    (h0 : risk s K (j+1) u + hitRisk s R p (j+1) v < 1) :
    ∃ y : Fin (ℓ-1) → H, Clean P S y ∧ w.passes s K y ∧
      risk s K j (tally u (w.failures s y)) +
        hitRisk s R p j (increase v (clearPair P (Finset.univ.image y))) < 1 := by
  obtain ⟨q,hv,hh⟩ := h.reserve_draw hq hl hS hw
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (by have := h.toSizeData.scale_pairs.1; omega)
  have hs : 0 < s := by linarith [h.large]
  have hc : Controlled q id S k := ⟨hk,fun y hy => (hv.clean y hy).mem,hv.cap⟩
  have ha : q.avg (fun y =>
      hitRisk s R p j (increase v (clearPair P (Finset.univ.image y)))) ≤
      (1-(s^12)⁻¹)*hitRisk s R p (j+1) v := by
    apply Law.deficit_step v (by positivity) (tolerance h.large)
    intro z
    exact (hh z.1 z.2).trans (q.prob_mono (fun _ _ => clear_draw.mpr))
  obtain ⟨y,hy,hp,hnew⟩ := hc.manage (h.budget (ℓ-1) (by omega)) (h.reserve_light S)
    h.large h.log u (fun _ => potential_nonneg ..) ha h0
  exact ⟨y,hv.clean y hy,hp,hnew⟩

theorem Ground.hit_sequence (h : Ground s K P W w ℓ k R)
    (hq : Quotas k p r R) (hl : 3 ≤ ℓ) (hS : S ⊆ W)
    (hw : ℓ*k + j*(ℓ-1) ≤ S.card + ℓ*p)
    (h0 : risk s K j u + hitRisk s R p j v < 1) :
    ∃ D : Fin j → Finset H, Draft s K P S w (ℓ-1) D ∧
      (∀ x, ((u x + halfCount s w D x : ℕ):ℝ) ≤ (s^8)⁻¹*K) ∧
      ∀ z, (R^7)⁻¹*p < ((v z + pairCount P D z : ℕ):ℝ) := by
  induction j generalizing S u v with
  | zero =>
    refine ⟨_,draft_nil P S w s K (ℓ-1),?_,?_⟩
    · have hu : risk s K 0 u < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (potential_nonneg ..)) h0
      intro x
      simpa [halfCount] using risk_clear h.large h.colors.le hu x
    have hv : hitRisk s R p 0 v < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (potential_nonneg ..)) h0
    have hs : 0 < s := by linarith [h.large]
    intro z
    simpa [pairCount] using hit_count (by positivity) hv z
  | succ j ih =>
    obtain ⟨y,hy,hp,hnew⟩ := h.hit_step hq hl hS (by omega) h0
    have hsize : (Finset.univ.image y).card = ℓ-1 := by
      rw [Finset.card_image_of_injective _ hy.inj,Finset.card_univ,Fintype.card_fin]
    have ha : ℓ*k + j*(ℓ-1) ≤ (S \ Finset.univ.image y).card + ℓ*p := by
      rw [Nat.succ_mul] at hw
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := Finset.univ.image y)
      omega
    obtain ⟨D,hD,hu,hv⟩ := ih (Finset.sdiff_subset.trans hS) ha hnew
    refine ⟨_,hD.add_draw hy hp,fun x => ?_,fun z => ?_⟩
    · rw [half_step]
      exact hu x
    rw [pair_step]
    exact hv z

theorem Ground.draw_reserve (h : Ground s K P W w ℓ k R)
    (hq : Quotas k p r R) (hl : 3 ≤ ℓ) :
    ∃ D : Fin p → Finset H, Draft s K P W w (ℓ-1) D ∧
      (∀ x, (halfCount s w D x:ℝ) ≤ (s^8)⁻¹*K) ∧
      ∀ z, ℓ*r < pairCount P D z := by
  obtain ⟨_,hu,_,hp,_⟩ := hq.facts hl h.length
  have he := risk_start h.large h.log (h.budget ℓ le_rfl).order
    (show (p:ℝ) ≤ K from (Nat.cast_le.mpr (by omega : p ≤ k)).trans h.le)
  have hw : ℓ*k+p*(ℓ-1) ≤ W.card+ℓ*p := by
    rw [h.pool,mul_comm ℓ p]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.sub_le ..)) _
  obtain ⟨D,hD,hx,hz⟩ := h.hit_sequence hq hl (Finset.Subset.refl _) hw
    (u := fun _ => 0) (v := fun _ => 0) (by
      unfold hitRisk
      linarith only [he,h.hits_start hq])
  refine ⟨D,hD,fun x => by simpa only [zero_add] using hx x,fun z => ?_⟩
  have hh := hu.trans (hz z)
  rw [zero_add] at hh
  exact_mod_cast hh

end Papers.Paper01.Coloring
