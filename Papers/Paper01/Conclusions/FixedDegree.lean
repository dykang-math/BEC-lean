module

public import Papers.Paper01.FinalResults
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Conclusions

open scoped Classical
open Papers.Shared

open Filter
open scoped Topology

/-- The exact loss at a fixed positive smaller maximum degree. -/
def critical (m : ℕ) : ℝ := (2*(m:ℝ)-1)/((m:ℝ)^2+2*m-1)

/-- All orders and all larger maximum degrees, with the smaller one fixed. -/
def AtDegree (m : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      d H F = m → (m:ℝ)*b H F ≤ (1-ε)*n → Packs H F

theorem le_critical_iff {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    ε ≤ critical m ↔ (m:ℝ)^2 ≤ (1-ε)*((m:ℝ)^2+2*m-1) := by
  have h : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  rw [critical,le_div_iff₀ (show 0 < (m:ℝ)^2+2*m-1 by linarith [sq_nonneg (m:ℝ)])]
  constructor <;> intro h' <;> linarith only [h']

open CliqueExample in
/-- Equality is on the nonpacking side, even without a large degree assumption. -/
theorem AtDegree.strict {m : ℕ} {ε : ℝ} (hm : 1 ≤ m) (h : AtDegree m ε) :
    critical m < ε := by
  by_contra! he
  have hc : (Fintype.card (Vertex m m) : ℝ) + 2 = ((m : ℝ) + 1) * (m + 1) := by
    exact_mod_cast card_add_two hm m
  have hn : (Fintype.card (Vertex m m) : ℝ) = (m : ℝ)^2 + 2*m - 1 := by linarith
  apply not_packs hm le_rfl
  apply h _ _ _ rfl rfl
  · simp only [d,maxDegree m hm,min_self]
  simpa only [b,maxDegree m hm,max_self,hn,sq] using (le_critical_iff hm ε).mp he

/-- Section 11.1, with the order threshold chosen before both m and ε. -/
theorem fixed_degree_threshold :
    ∃ n₀ : ℕ, 0 < n₀ ∧ MainAt n₀ ∧ ∀ m : ℕ, max 1 ⌈Real.sqrt n₀⌉₊ ≤ m →
      ∀ ε : ℝ, 0 < ε → ε < 1 → (AtDegree m ε ↔ critical m < ε) := by
  obtain ⟨n₀,h₀,h⟩ := theorem11
  refine ⟨n₀,h₀,h,?_⟩
  intro m hm ε _ hu
  obtain ⟨hm,hM⟩ := max_le_iff.mp hm
  refine ⟨AtDegree.strict hm,?_⟩
  intro ht n V W _ _ hn hw H F _ _ hd hp
  rcases le_or_gt ε (1/2) with hf|hf
  · apply largeDegreeBECAt_of_mainAt h n V W hn hw H F (hd.symm ▸ hM)
    rw [bec_product_eq,hd]
    by_contra! hc
    exact ht.not_ge ((le_critical_iff hm ε).mpr
      (quadratic_of_bec_failure hm (hd ▸ d_le_b H F) hf hp hc))
  exact good_zero_of_half_lt ⟨hf,hu⟩ n V W hn hw H F (Nat.zero_le _) (by rwa [hd])

/-- The asymptotic in Section 11.1 in scaled form. -/
theorem critical_limit : Tendsto (fun m : ℕ => (m:ℝ)*critical m) atTop (𝓝 2) := by
  have hi : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (2:ℝ)) |>.sub hi).div
    (((tendsto_const_nhds (x := (1:ℝ))).add (hi.const_mul 2)).sub (hi.pow 2))
    (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hp : 0 < (m:ℝ) := by linarith
  have hd : 0 < (m:ℝ)^2+2*m-1 := by linarith [sq_nonneg (m:ℝ)]
  dsimp [critical]
  rw [show 1+2*(m:ℝ)⁻¹-((m:ℝ)^2)⁻¹ = ((m:ℝ)^2+2*m-1)/(m:ℝ)^2 by
    field_simp]
  field_simp

/-- The order and smaller degree of any counterexample are simultaneously bounded. -/
theorem bounded_exceptions :
    ∃ n₀ m₀ : ℕ, 0 < n₀ ∧ MainAt n₀ ∧ LargeDegreeBECAt m₀ ∧
      ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
      ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
        (H.maxDegree+1)*(F.maxDegree+1) ≤ n+1 → ¬ Packs H F →
        n < n₀ ∧ d H F < m₀ := by
  obtain ⟨n₀,hn,h⟩ := theorem11
  obtain ⟨m₀,hm⟩ := largeDegreeBEC
  refine ⟨n₀,m₀,hn,h,hm,?_⟩
  intro n V W _ _ hV hW H F _ _ hp hb
  exact ⟨lt_of_not_ge fun he => hb (h n he V W hV hW H F hp),
    lt_of_not_ge fun he => hb (hm n V W hV hW H F he hp)⟩

/-- Any deviation from the exact threshold yields a BEC counterexample of order
at least eight. Thus validity for all orders from four on would suffice. -/
theorem threshold_or_exception {ε : ℝ} (hε : 0 < ε) (hh : ε ≤ 1/2) :
    d₀ ε = thresholdR ε ∨
    ∃ (n : ℕ) (V W : Type) (_ : Fintype V) (_ : Fintype W),
      Fintype.card V = n ∧ Fintype.card W = n ∧ 8 ≤ n ∧
      ∃ (H : SimpleGraph V) (F : SimpleGraph W)
        (_ : DecidableRel H.Adj) (_ : DecidableRel F.Adj),
        thresholdR ε ≤ d H F ∧ (H.maxDegree+1)*(F.maxDegree+1) ≤ n+1 ∧ ¬ Packs H F := by
  have h := corollary13.1 ε hε (by linarith)
  by_cases hg : Good ε (thresholdR ε)
  · exact Or.inl (le_antisymm (h.2 hg) (thresholdR_le_of_good hε hh _ h.1))
  right
  by_contra hn
  apply hg
  intro n V W _ _ hV hW H F _ _ hd hp
  by_contra hbad
  have hc := bec_of_thresholdR_le hε hh hd (d_le_b H F) hp
  have ha := (two_le_thresholdR hε hh).trans hd
  have hb := ha.trans (d_le_b H F)
  have h9 : 3*3 ≤ n+1 := (Nat.mul_le_mul (Nat.succ_le_succ ha)
    (Nat.succ_le_succ hb)).trans hc
  exact hn ⟨n,V,W,_,_,hV,hW,by omega,H,F,_,_,hd,by rwa [bec_product_eq],hbad⟩

end Papers.Paper01.Conclusions
