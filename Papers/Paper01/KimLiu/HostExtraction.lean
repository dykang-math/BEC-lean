module

public import Papers.Paper01.KimLiu.HostScales

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The scale controlling the host subproblem is bounded before the order
and the graph are chosen. -/
def Extract {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (d K : ℕ) (C : ℕ → ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : W → Option I) (t p a h z Z : ℕ),
    Profile G c d t ((Fintype.card W+1)/(d+1)) p a h z ∧ Fintype.card W/K ≤ p ∧
    0 < Z ∧ Z ≤ 2*K ∧ Fintype.card W ≤ Z*z ∧ C Z*h ≤ Fintype.card W ∧ C Z ≤ Fintype.card W

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

theorem Extract.mono {K : ℕ} {C : ℕ → ℕ} (ex : Extract G d k C) (hk : 0 < k) (h : k ≤ K) :
    Extract G d K C := by
  obtain ⟨J,iJ,l,b,P,q,u,v,Z,hs,ht,hz,hk',hn,he,hc⟩ := ex
  exact ⟨J,iJ,l,b,P,q,u,v,Z,hs,(Nat.div_le_div_left h hk).trans ht,hz,by omega,hn,he,hc⟩

def Stage (d t k : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (W I : Type) [Fintype W] [Fintype I], k ≤ Fintype.card W →
    Fintype.card I + t = d+1 → ∀ (G : SimpleGraph W) [DecidableRel G.Adj],
    Dense d (Fintype.card W) G → ∀ L : I → Finset W,
    (∀ i, Sparse G ((Fintype.card W+1)/(d+1)) (Fintype.card W/k) (L i)) →
    (∀ i j, i ≠ j → Disjoint (L i) (L j)) → Extract G d k C

theorem next_stage (hd : 2 ≤ d) (ht : 0 < t) (hk : 0 < k) {C : ℕ → ℕ}
    (ih : 2 ≤ t → Stage d (t-1) k C) : ∃ K > 0, Stage d t K C := by
  obtain ⟨K,hkK,hK⟩ := bracket hd hk C
  refine ⟨K,by omega,?_⟩
  intro V J _ _ hn he H _ hH L hs hdis
  obtain ⟨a,h,hb,hc,hc'⟩ := hK _ hn
  by_cases hr : 2 ≤ t → ∀ U, (∀ i, Disjoint U (L i)) →
      ¬ Sparse H ((Fintype.card V+1)/(d+1)) (Fintype.card V/k) U
  · obtain ⟨c,hc₁⟩ := profile_of_cores hb ht he (hH.missing rfl) L hs hdis hr
    exact ⟨J,inferInstance,c,t,_,a,h,_,2*k,hc₁,le_rfl,by omega,by omega,
      double_div hk (by omega),hc,hc'⟩
  push Not at hr
  obtain ⟨ht',U,hU,hsp⟩ := hr
  let L' : Option J → Finset V := fun j => j.elim U L
  refine Extract.mono (ih ht' V (Option J) (by omega)
    (by rw [Fintype.card_option]; omega) H hH L' ?_ ?_) hk hkK
  · rintro (_ | j)
    · exact hsp
    · exact (hs j).mono (Nat.div_le_div_left hkK hk)
  rintro (_ | i) (_ | j) hne
  · exact (hne rfl).elim
  · exact hU j
  · exact (hU i).symm
  · exact hdis i j fun hh => hne (congrArg some hh)

theorem stages (hd : 2 ≤ d) (C : ℕ → ℕ) (t : ℕ) :
    0 < t → ∃ K > 0, Stage d t K C := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht
    by_cases h : t = 0
    · subst t
      exact next_stage hd ht (k := 1) (by omega) (fun h => by omega)
    obtain ⟨k,hk,hs⟩ := ih (by omega)
    exact next_stage hd ht hk (fun _ => hs)

theorem extraction (hd : 2 ≤ d) (C : ℕ → ℕ) :
    ∃ K > 0, ∀ (W : Type) [Fintype W], K ≤ Fintype.card W →
      ∀ (G : SimpleGraph W) [DecidableRel G.Adj], Dense d (Fintype.card W) G →
        Extract G d K C := by
  obtain ⟨K,hK,hs⟩ := stages hd C (d+1) (Nat.succ_pos d)
  refine ⟨K,hK,?_⟩
  intro V _ hn H _ hH
  exact hs V Empty hn (by simp) H hH (fun _ => ∅) (fun i => nomatch i)
    (fun i => nomatch i)

end Papers.Paper01.KimLiu
