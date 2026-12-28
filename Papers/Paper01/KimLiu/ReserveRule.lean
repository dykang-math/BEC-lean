module

public import Papers.Paper01.KimLiu.Bookmarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

variable [Fintype V] [DecidableRel H.Adj]

variable [Fintype W] {L : ℕ} {R' : J → Finset W}

theorem reserve_rule (hd : H.maxDegree ≤ d)
    (hf : (d+1)*r*(d+1)^2 < (flex d H).card)
    (hg : Spacious G d ((d+1)*r) l K) (hk : 1 ≤ K)
    (hρ : 0 < ρ) (hu : 4*ρ ≤ 1) (hγ : (K:ℝ)^(d+1)*(4*ρ) ≤ 1) :
    Greedy.Rule (fun Q => ∃ S f, Booked H G d Q S f) r (requests Finset.univ (d+1))
      (fun _ => 4*ρ) (accepts H G) ρ 2 := by
  intro Q hQ hr p hp
  obtain ⟨S,f,h⟩ := hQ
  have hq := h.small.trans (Nat.mul_le_mul_left _ hr.le)
  have hs := (reach_card hd S 2).trans_lt ((Nat.mul_le_mul_right _ hq).trans_lt hf)
  obtain ⟨x,hx,hf'⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  have hb := h.small
  have hc := Nat.mul_le_mul_left (d+1) hr
  rw [Nat.mul_succ] at hc
  obtain ⟨g,hg',he,I,hI,hc',hw⟩ := weighted_star (a := Prod.fst) (R' := Prod.snd)
    hd hx hf' h.placed hg (by omega) hp (fun _ hi =>
      Nat.le_of_lt_succ (mem_requests.mp hi).2.2) (Finset.Subset.refl _)
  obtain ⟨he',hh⟩ := h.enlarge hd hf' he hg'
  refine ⟨(x,g),he',⟨insert x (H.neighborFinset x ∪ S),g,by convert hh using 1;ext; simp⟩,?_,?_⟩
  · intro i _
    unfold accepts
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hb' : (K:ℝ)^((H.neighborFinset x).card+1)*(4*ρ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hk)
      (Nat.succ_le_succ ((H.degree_le_maxDegree x).trans hd))) (by positivity)).trans hγ
  have hI' : ∑ i ∈ I, p i ≤ ∑ i ∈ requests Finset.univ (d+1), p i * accepts H G (x,g) i := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hI
      (fun j hj _ => mul_nonneg (hp j hj) (by unfold accepts;split <;> simp)))
    refine le_of_eq (Finset.sum_congr rfl (fun j hj => ?_))
    have hm : CanMove H G g x j := ⟨(hc' j hj).1,
      fun y hy => (hc' j hj).2 y ((H.mem_neighborFinset _ _).mpr hy)⟩
    simp [accepts,hm]
  rw [← Finset.sum_mul]
  apply le_trans _ hI'
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 4*ρ)).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun j hj => hp j (hI hj)) hb'

/-- A simultaneous reservoir for all vertices and d-subsets. No target
    may be dropped after its image is provisionally used. -/
theorem reserve_selection (hd : H.maxDegree ≤ d)
    (hf : (d+1)*r*(d+1)^2 < (flex d H).card)
    (hg : Spacious G d ((d+1)*r) l K) (hk : 1 ≤ K)
    (hρ : 0 < ρ) (hu : 4*ρ ≤ 1) (hγ : (K:ℝ)^(d+1)*(4*ρ) ≤ 1)
    (hc : ((requests (Finset.univ : Finset W) (d+1)).card:ℝ) ≤ Real.exp (ρ/2^2*(r*ρ)))
    (hh : (k:ℝ) ≤ r*(2*ρ)) :
    ∃ S C f, Placement H G S f ∧ S.card ≤ (d+1)*r ∧ Reserve H G S C f d k := by
  have : Nonempty W := Fintype.card_pos_iff.mp (hg.many.trans_le hg.ground)
  have h := reserve_rule hd hf hg hk hρ hu hγ
  have h₀ : Booked H G d ∅ ∅ (fun _ => Classical.arbitrary W) := by
    exact ⟨⟨by simp,by simp⟩,by simp,by simp,by simp,by simp⟩
  obtain ⟨Q,⟨S,f,hQ⟩,he,hb⟩ := h.simultaneous ⟨_,_,h₀⟩ hρ (by linarith) hc
  refine ⟨S,_,f,hQ.placed,by rw [← he]; exact hQ.small,hQ.reserve ?_⟩
  intro i hi
  exact hh.trans (by simpa [show 4*ρ - 2*ρ = 2*ρ by ring] using hb i hi)

end Papers.Paper01.KimLiu
