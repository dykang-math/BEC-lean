module

public import Papers.Paper01.KimLiu.ResidualEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Regular

/-- Almost-spanning extension with a fixed admissible initial size
    and arbitrary final accuracy. -/
theorem near_spanning {d Z : ℕ} (hd : 2 ≤ d) (hz : 0 < Z) : NearSpanning d Z := by
  obtain ⟨J,M,r,δ,b⟩ := balance_scale d Z
  obtain ⟨p,hp⟩ := reduction_rate (by omega : 0 < d) b.pos (by linarith only [b.tiny])
  let γ := width p d/4
  have hw := width_pos hp.pos d
  have hγ : 0 < γ := by unfold γ;positivity
  have hγ' : γ ≤ 1/4 := div_le_div_of_nonneg_right
    (width_le hp.pos (by linarith only [hp.small]) d) (by norm_num)
  obtain ⟨t,ht⟩ := initial_rate d M hp.pos hγ
  refine ⟨t,?_⟩
  intro a ha
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  obtain ⟨N,hN⟩ := embed_residual b hz hp ht hγ hγ' (by unfold γ; linarith only [hw])
    (by positivity : 0 < 1/(a:ℝ)) ((div_le_iff₀ (by positivity)).mpr (by simpa using ha'))
  refine ⟨N,?_⟩
  intro n hn V W _ _ hv hw H G _ _ hH hG hf S f s hs
  subst n
  let B := Finset.univ \ S.image f
  have hb : Fintype.card ↥B = Fintype.card V - S.card :=
    (Fintype.card_coe B).trans (s.free_card hw)
  have hd' : Dense d (Fintype.card W) G := hw.symm ▸ hG
  have hm (x : ↥B) (U : Finset ↥B) :
      miss (G.induce (B : Set W)) x U ≤ hostMiss d (Fintype.card V) :=
    (hd'.induced B x U).trans_eq (congrArg (hostMiss d) hw)
  have hl : Eligible H S (boundaryList H G S f B) d (Fintype.card V) := by
    rw [← hw]
    exact hd'.boundary S f B
  obtain ⟨T,g,hu,hi,hh,he,hr⟩ := hN V ↥B H (G.induce (B : Set W)) S _
    hn hb hH hf hs hm hl
  obtain ⟨j,hj,hj'⟩ := s.join (B := B) Finset.disjoint_sdiff hu hi hh he
  exact ⟨S ∪ T,Finset.subset_union_left,j,hj,hj',leftover_size ha S T (by omega) hr⟩

theorem many (d : ℕ) (hd : 2 ≤ d) : Many d :=
  many_of_near_spanning fun _ hz => near_spanning hd hz

end Papers.Paper01.KimLiu
