module

public import Papers.Paper01.KimLiu.JoinPlacement
public import Papers.Shared.GraphTheory.ApproximateEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Regular
variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {X S T : Finset V} {B : Finset W} {f : V → W} {x y : V} {w : W}
  {d n M J Z r t a k : ℕ} {γ p ε δ η ρ : ℝ}

/-- The allowance t for the prescribed vertices is independent of ρ.
    The threshold N can depend on ρ. -/
theorem embed_residual (b : BalanceScale d Z J M r δ) (hz : 0 < Z)
    (rate : ReductionRate d δ p) (h : InitialRate d M t p γ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/4) (hγ'' : γ ≤ width p d/2)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ N : ℕ, ∀ (V W : Type) [Fintype V] [Fintype W],
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
        (S : Finset V) (L : V → Finset W),
      N ≤ Fintype.card V → Fintype.card W = Fintype.card V - S.card →
      H.maxDegree ≤ d → Fintype.card V ≤ Z*(flex d H).card →
      t*S.card ≤ Fintype.card V →
      (∀ x B, miss G x B ≤ hostMiss d (Fintype.card V)) →
      Eligible H S L d (Fintype.card V) →
      ∃ T : Finset V, ∃ g : V → W, T ⊆ Finset.univ \ S ∧ Set.InjOn g T ∧
        (∀ x ∈ anchors H S, g x ∈ L x) ∧
        (∀ x ∈ T, ∀ y ∈ T, H.Adj x y → G.Adj (g x) (g y)) ∧
        (((Finset.univ \ S) \ T).card:ℝ) ≤ ρ*Fintype.card W := by
  have hp := rate.pos
  obtain ⟨τ,ζ,ε,C,hC⟩ := embedding_scale d hp (by linarith only [rate.small]) hγ'' hρ hρ'
  let η := min (ρ/4) (p/4)
  have hη : 0 < η := by unfold η; positivity
  have he : 2*η ≤ ρ/2 := by linarith only [show η ≤ ρ/4 from min_le_left _ _]
  obtain ⟨N,hn⟩ := allocate_residual b hz rate h hγ hγ' (hC C le_rfl).regular
    hη (min_le_right _ _) C
  refine ⟨N,?_⟩
  intro V W _ _ H G _ _ S L hV hW hd hf hs hm hl
  obtain ⟨I,inst,ne,U,c,f,hc,hu,ha⟩ := hn V W H G S L hV hW hd hf hs hm hl
  obtain ⟨i⟩ := ne
  obtain ⟨w,_⟩ := Finset.card_pos.mp (hu.pos.trans_le (hu.size i).1)
  let _ : Nonempty W := ⟨w⟩
  let e : EmbeddingData H G I :=
    ⟨U,Finset.univ \ S,anchors H S,L,f,d,c,p,γ,ρ,τ,ζ,ε,η,2*η,hd,hu,ha,hC c hc,he⟩
  obtain ⟨T,g,ht,_,hi,_,ha',hg,hh⟩ := approximate_embedding e
  exact ⟨T,g,ht,hi,ha',hg,hh⟩

end Papers.Paper01.KimLiu
