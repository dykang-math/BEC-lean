module

public import Papers.Paper01.KimLiu.LoadTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared


open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

variable {v z : ℝ}

variable [Nonempty I] [DecidableRel H.Adj] {E : Finset V}
  {L : (V → I) → V → Finset I} {key : V → V} {x y z' : V} {e : ℝ}

variable {A : Finset V} {f g : V → I} {n : ℕ}

/-- Balance all cluster populations after accounting for anchors and
    simultaneously sampled seeds. No independence of lists is assumed. -/
theorem seed_balance (c : ClusterRange d (Fintype.card I) m δ)
    (hd : H.maxDegree ≤ d) (hl : TestLists H X P E L d m)
    (hkey : ∀ x ∈ Y, key x ∈ reach H {x} 2)
    (hloc : ∀ x ∈ X, ∀ σ τ, (∀ y ∈ reach H {x} 2, σ y = τ y) → L σ x = L τ x)
    (hm : ∀ i T, miss R i T ≤ m)
    (ht : ∀ σ, ∀ T : Finset I, d*m < T.card → ∀ x ∈ X,
      (H.neighborFinset x ∩ X).card*m < (T ∩ L σ x).card)
    (hn : n = X.card + A.card + Y.card)
    (w : Allowance (Fintype.card V) (Fintype.card I) d r X.card P.card A.card E.card e δ)
    (ha : ∀ i, (Fintype.card I:ℝ)*drift (Fintype.card I) d r +
      population A f {i} + e < (X.card:ℝ)/Fintype.card I) :
    ∃ σ g, (∀ x ∈ X, g x ∈ L σ x) ∧
      (∀ x ∈ X, ∀ y ∈ X, H.Adj x y → R.Adj (g x) (g y)) ∧
      ∀ i, (population X g {i}:ℝ) + population A f {i} +
        population Y (fun y => σ (key y)) {i} ≤
        (n:ℝ)/Fintype.card I + drift (Fintype.card I) d r := by
  obtain ⟨σ,h₁,h₂⟩ := choose_seeds c hd hl hkey hloc w.error w.variance
  let u (y) := σ (key y)
  obtain ⟨g,hg,hh,hg'⟩ := rank_balance hd X (L σ) r (leftTarget n A Y f u) hm c.large
    (ht σ) (target_total hn f u) (fun i => target_lower hn (h₁ i) (ha i))
    w.error w.sample (fun T hT ht' =>
      ⟨fun x => credit H X L m T x σ,
        fun _ _ => rankQuota_rank (Finset.card_pos.mpr (Finset.insert_nonempty _ _)) c.pos _,
        w.cut hn f h₁ T (h₂ T hT ht')⟩)
  refine ⟨σ,g,hg,hh,fun i => ?_⟩
  have hz := hg' i
  unfold leftTarget u at hz
  unfold drift
  linarith only [hz]

end Papers.Paper01.KimLiu
