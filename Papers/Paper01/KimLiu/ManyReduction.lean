module

public import Papers.Paper01.KimLiu.ReserveSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The tolerated size of the initial placement is fixed before the
    requested accuracy of the almost-spanning extension. -/
def NearSpanning (d Z : ℕ) : Prop :=
  ∃ M : ℕ, ∀ A : ℕ, 0 < A → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V W : Type) [Fintype V] [Fintype W],
      Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
      H.maxDegree ≤ d → Dense d n G → n ≤ Z*(flex d H).card →
    ∀ (S : Finset V) (f : V → W), Placement H G S f → M*S.card ≤ n →
      ∃ T : Finset V, S ⊆ T ∧ ∃ g, Placement H G T g ∧ (∀ x ∈ S, g x = f x) ∧
        A*(n-T.card) ≤ n

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

variable [Fintype V] [DecidableRel H.Adj]

variable [Fintype W] {L : ℕ} {R' : J → Finset W}

theorem prepare_reserve (d Z M : ℕ) :
    ∃ A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀,
    ∀ (V W : Type) [Fintype V] [Fintype W],
      Fintype.card W = n →
    ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
      H.maxDegree ≤ d → Dense d n G → n ≤ Z*(flex d H).card →
    ∃ S C f k, Placement H G S f ∧ M*S.card ≤ n ∧ n ≤ A*k ∧ Reserve H G S C f d k := by
  obtain ⟨R,A,n₀,hA,hh⟩ := reserve_sizes d Z M
  refine ⟨A,n₀,hA,?_⟩
  intro n hn V W _ _ hw H G _ _ hd hg hf
  subst n
  let n := Fintype.card W
  let r := n/R
  let ρ := 1/(inverseRate d:ℝ)
  obtain ⟨hn',hl,hm,hf',ha,hc⟩ := hh _ hn _ hf
  obtain ⟨hρ,hu,hγ⟩ := inverse_rate_bounds d
  have h₀ : (requests (Finset.univ : Finset W) (d+1)).card ≤ n+n*(n+1)^(d+1) := by
    have h := checks_card (Finset.univ : Finset W) (d+1)
    rw [checks,Finset.card_disjSum,Finset.card_univ] at h
    exact (Nat.le_add_left _ _).trans h
  have he : ((r/inverseRate d:ℕ):ℝ) ≤ r*(2*ρ) := by
    have hh := Nat.div_mul_le_self r (inverseRate d)
    have hp : 0 < inverseRate d := by unfold inverseRate;positivity
    have ht : ((r/inverseRate d:ℕ):ℝ) ≤ r*ρ := by
      unfold ρ
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      exact_mod_cast hh
    exact ht.trans (mul_le_mul_of_nonneg_left (by change 0 < ρ at hρ;linarith) (by positivity))
  obtain ⟨S,C,f,hp,hb,hs⟩ := reserve_selection hd hf' (hg.spacious hn' hl)
    (by omega) hρ hu hγ ((Nat.cast_le.mpr h₀).trans hc) he
  exact ⟨S,C,f,_,hp,(Nat.mul_le_mul_left M hb).trans hm,ha,hs⟩

theorem many_of_near_spanning (h : ∀ Z, 0 < Z → NearSpanning d Z) : Many d := by
  intro μ hμ _
  obtain ⟨Z,hZ⟩ := exists_nat_gt (1/μ)
  have hz := (div_lt_iff₀ hμ).mp hZ
  have hZ' : 0 < Z := Nat.pos_of_ne_zero (by intro e; norm_num [e] at hz)
  obtain ⟨M,hm⟩ := h Z hZ'
  obtain ⟨A,a,hA,ha⟩ := prepare_reserve d Z M
  obtain ⟨b,hb⟩ := hm A hA
  refine ⟨max a b,?_⟩
  intro n hn V W _ _ hv hw H G _ _ hd hg hf
  have hf' : n ≤ Z*(flex d H).card := by
    exact_mod_cast (show (n:ℝ) ≤ Z*((flex d H).card:ℝ) by
      linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) Z),
        mul_le_mul_of_nonneg_right hz.le (Nat.cast_nonneg (α:=ℝ) n)])
  obtain ⟨S,C,f,k,hp,hs,hk,hr⟩ := ha n (le_trans (le_max_left _ _) hn) V W hw H G hd hg hf'
  obtain ⟨T,ht,g,hg',he,hc⟩ := hb n (le_trans (le_max_right _ _) hn) V W hv hw H G
    hd hg hf' S f hp hs
  have hh := Nat.le_of_mul_le_mul_left (hc.trans hk) hA
  exact (hr.extend ht he).complete hg' hd (by omega) (by omega)

end Papers.Paper01.KimLiu
