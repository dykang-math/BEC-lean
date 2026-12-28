module

public import Papers.Paper01.KimLiu.MarkedClique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

def bonus {W J : Type} (G : SimpleGraph W) (v : J → W) (targets : J → Finset W)
    (I : Finset J) (p : J → ℝ) (b : Marked W) : ℝ :=
  ∑ i ∈ I.filter (fun i => b.Fits G (v i) (targets i)), p i

def centerRate (t R K : ℕ) : ℝ :=
  ((K:ℝ)^t * (1+(t:ℝ)*R*lossFactor R (t-1)))⁻¹

theorem centerRate_pos {K : ℕ} (t R : ℕ) (hk : 0 < K) : 0 < centerRate t R K := by
  unfold centerRate
  have := lossFactor_pos R (t-1)
  positivity


variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

variable {targets : J → Finset W}

omit [DecidableRel G.Adj] in
theorem mark_clique (hu : U ⊆ S) (hcl : G.IsNClique t U) (ht : 0 < t) :
    ∃ b : Marked W, b.Ready G t S ∧ b.block = U := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hcl.card_eq.symm ▸ ht : 0 < U.card)
  have he : (Marked.mk x (U.erase x)).block = U := Finset.insert_erase hx
  exact ⟨_,⟨he.le.trans hu,Finset.notMem_erase _ _,he.symm ▸ hcl⟩,he⟩

omit [DecidableRel G.Adj] in
theorem bonus_le_selection {b : Marked W} {J' : Finset J} (hp : ∀ i ∈ I, 0 ≤ p i)
    (hJ : J' ⊆ I) (hf : ∀ i ∈ J', b.Fits G (v i) (targets i))
    (hq : ∑ i ∈ I, p i ≤ (K:ℝ)^t * ∑ i ∈ J', p i) (hk : 0 < K) (R : ℕ) :
    (1+(t:ℝ)*R*lossFactor R (t-1))*(centerRate t R K * ∑ i ∈ I, p i)
      ≤ bonus G v targets I p b := by
  have hc := lossFactor_pos R (t-1)
  have hh : (1+(t:ℝ)*R*lossFactor R (t-1))*(centerRate t R K * ∑ i ∈ I, p i) =
      (∑ i ∈ I, p i) / (K:ℝ)^t := by
    unfold centerRate
    field_simp
  rw [hh]
  apply le_trans ((div_le_iff₀' (by positivity : (0:ℝ) < K^t)).mpr hq)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_filter.mpr ⟨hJ hi,hf i hi⟩)
    fun i hi _ => hp i (Finset.mem_filter.mp hi).1

omit [DecidableRel G.Adj] in
theorem score_cap (ht : 0 < t) (p : J → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i)
    (h : ∀ b : Marked W, b.Ready G t S →
      (∑ x ∈ b.block, w x) + bonus G v targets I p b < M) :
    CliqueCap G S t w M := by
  intro U hu hc
  obtain ⟨b,hb,rfl⟩ := mark_clique hu hc ht
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ bonus G v targets I p b from
    Finset.sum_nonneg fun _ hi => hp _ (Finset.mem_filter.mp hi).1)) (h b hb).le

/-- If no clique beats the desired combined score on weight alone, discard
    fewer than l low-weight vertices. Every remaining clique is then good
    enough provided its center earns the prescribed bonus. -/
theorem score_band (ht : 0 < t) (hl : 0 < l) (hm : 4*l ≤ m) (hR : m ≤ R*l)
    (hs : t*m ≤ S.card + l) (hc : S.card ≤ t*m)
    (hd : ∀ x ∈ S, miss G x S ≤ m) (hr : Robust G m (4*l) S)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hcap : CliqueCap G S t w ((∑ x ∈ S, w x) / m + H)) :
    ∃ T ⊆ S, S.card < T.card+l ∧ ∀ U ⊆ T, U.card = t →
      (∑ x ∈ S, w x) / m ≤ ∑ x ∈ U, w x + (t:ℝ)*R*lossFactor R (t-1)*H := by
  have mp : 0 < m := by omega
  have sp : 0 < S.card := by
    have := Nat.le_mul_of_pos_left m ht
    omega
  obtain ⟨x,hx,hx'⟩ := Finset.exists_max_image S w (Finset.card_pos.mp sp)
  have hgap := weighted_gap (k := t-1) (R := R) (e := t*m-S.card) mp
    (le_trans hR (Nat.mul_le_mul_left R (by omega))) (by rw [Nat.sub_add_cancel ht];omega)
    (by omega) hd hr hw (by rw [Nat.sub_add_cancel ht]; exact hcap) hx hx'
  have hM : (m:ℝ)*((∑ y ∈ S, w y) / m + H) - ∑ y ∈ S, w y = m*H := by
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    ring
  have hu := hgap.2
  rw [hM] at hu
  obtain ⟨T,hT,he,hw'⟩ := weight_cut hu mp (C := R) (z := l) (by exact_mod_cast hR)
  refine ⟨T,hT,he,fun U hU hsize => ?_⟩
  have hh := Finset.sum_le_sum (s := U) fun y hy => hw' y (hU hy)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,hsize,← Finset.mul_sum] at hh
  have hh' := Finset.sum_le_sum hx'
  rw [Finset.sum_const,nsmul_eq_mul] at hh'
  have he' := hh'.trans (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ (t:ℝ)*m by
    exact_mod_cast hc) (hw _ hx))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
  linarith only [hh,he']

/-- Optimize the vertex score and the total weight of compatible swaps
    in one and the same marked clique. -/
theorem marked_reward (ht : 3 ≤ t) (hl : 0 < l) (hm : 4*l ≤ m) (hR : m ≤ R*l)
    (hs : t*m ≤ S.card + l) (hc : S.card ≤ t*m)
    (hSB : S ⊆ B) (hd : ∀ x ∈ B, miss G x S ≤ m) (hr : Robust G m (4*l) S)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hp : ∀ i ∈ I, 0 ≤ p i)
    (htg : ∀ i ∈ I, (targets i).card < t)
    (hv : ∀ i ∈ I, v i ∈ B ∧ targets i ⊆ B) :
    ∃ b : Marked W, b.Ready G t S ∧
      (∑ x ∈ S, w x) / m + centerRate t R (t*R) * (∑ i ∈ I, p i)
        ≤ (∑ x ∈ b.block, w x) + bonus G v targets I p b := by
  by_contra! hn
  have hk : 0 < t*R := Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_right (by omega : 0 < R*l))
  have hcap := score_cap (by omega : 0 < t) p hp hn
  obtain ⟨T,hT,he,hcut⟩ := score_band (by omega : 0 < t) hl hm hR hs hc
    (fun x hx => hd x (hSB hx)) hr hw hcap
  have hsize : T.card ≤ (t*R)*l := by
    rw [mul_assoc]
    exact (Finset.card_le_card hT).trans (hc.trans (Nat.mul_le_mul_left _ hR))
  obtain ⟨b,hb,J',hj,hf,hq⟩ := weighted_mark ht hl hm hsize (by omega) (hT.trans hSB)
    (fun x hx => (miss_mono G x hT).trans (hd x hx)) (hr.inherit hT le_rfl le_rfl) hp htg v hv
  have h₁ := bonus_le_selection hp hj hf hq hk R
  have h₂ := hcut _ hb.sub hb.clique.card_eq
  have h₃ := hn b ⟨hb.sub.trans hT,hb.fresh,hb.clique⟩
  linarith only [h₁,h₂,h₃]

end Papers.Paper01.KimLiu
