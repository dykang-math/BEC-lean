module

public import Papers.Paper01.KimLiu.Placement

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The old image meets the new constraints and the new image meets the old ones. -/
def CanMove {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W)
    (f : V → W) (z : V) (i : W × Finset W) : Prop :=
  (∀ y ∈ i.2, G.Adj (f z) y) ∧ ∀ y, H.Adj z y → G.Adj i.1 (f y)

/-- Every possible request has at least k available, mutually nonadjacent centers.
    Their closed neighborhoods are already embedded. -/
structure Reserve {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W)
    (S C : Finset V) (f : V → W) (d k : ℕ) : Prop where
  sub : C ⊆ S
  fixed : ∀ z ∈ C, ∀ y, H.Adj z y → y ∈ S
  stable : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y
  enough : ∀ v (T : Finset W), T.card ≤ d → k ≤ (C.filter fun z => CanMove H G f z (v,T)).card

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

theorem CanMove.congr (h : CanMove H G f z (v,X)) (hz : g z = f z)
    (he : ∀ y, H.Adj z y → g y = f y) : CanMove H G g z (v,X) :=
  ⟨by rw [hz]; exact h.1,fun y hy => by rw [he y hy]; exact h.2 y hy⟩

theorem Reserve.extend (r : Reserve H G S C f d k) (hs : S ⊆ T)
    (he : ∀ y ∈ S, g y = f y) : Reserve H G T C g d k := by
  refine ⟨r.sub.trans hs,fun z hz y hy => hs (r.fixed _ hz _ hy),r.stable,fun v A ha =>
    (r.enough v A ha).trans (Finset.card_le_card ?_)⟩
  intro z hz
  obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,h.congr (he _ (r.sub hz)) (fun _ hy => he _ (r.fixed _ hz _ hy))⟩

theorem Reserve.consume (r : Reserve H G S C f d (k+1))
    (hz : z ∈ C) (he : ∀ y ∈ S, y ≠ z → g y = f y) :
    Reserve H G (insert x S) (C.erase z) g d k := by
  have hs := Finset.erase_subset z C
  refine ⟨(hs.trans r.sub).trans (Finset.subset_insert _ _),
    fun b hb y hy => Finset.mem_insert_of_mem (r.fixed _ (hs hb) _ hy),
    fun a ha b hb => r.stable _ (hs ha) _ (hs hb),fun v A ha => ?_⟩
  let E := C.filter fun y => CanMove H G f y (v,A)
  have hm : k+1 ≤ E.card := r.enough v _ ha
  refine le_trans (show k ≤ (E.erase z).card by
    by_cases h : z ∈ E
    · have := Finset.card_erase_add_one h; omega
    rw [Finset.erase_eq_of_notMem h]; omega) (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
  obtain ⟨hy,h⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hy⟩,
    h.congr (he _ (r.sub hy) hne) fun w hw => he _ (r.fixed y hy _ hw)
      (fun e => r.stable _ hy _ hz (e ▸ hw))⟩

/-- Complete a near-spanning embedding by one exchange per omitted vertex. -/
theorem Reserve.complete [Fintype V] [Fintype W] [DecidableRel H.Adj]
    (r : Reserve H G S C f d k) (h : Placement H G S f) (hd : H.maxDegree ≤ d)
    (hn : Fintype.card V ≤ Fintype.card W) (hk : Fintype.card V ≤ S.card + k) :
    Contains G H := by
  induction k generalizing S C f
  all_goals
    by_cases hall : S = Finset.univ
    · subst S
      exact ⟨f,fun _ _ e => h.inj (Finset.mem_univ _) (Finset.mem_univ _) e,
        fun _ _ => h.adj _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
    have hl := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hall)
    rw [Finset.card_univ] at hl
  · omega
  · rename_i k ih
    obtain ⟨x,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset V).card by simpa using hl)
    obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (S.image f).card < (Finset.univ : Finset W).card by
        rw [Finset.card_univ]; exact Finset.card_image_le.trans_lt (hl.trans_le hn))
    let A := (H.neighborFinset x ∩ S).image f
    have ha : A.card ≤ d := Finset.card_image_le.trans
      ((Finset.card_le_card Finset.inter_subset_left).trans ((H.degree_le_maxDegree x).trans hd))
    obtain ⟨z,hz⟩ := Finset.card_pos.mp ((Nat.succ_pos _).trans_le (r.enough u _ ha))
    obtain ⟨hz,hmove⟩ := Finset.mem_filter.mp hz
    obtain ⟨g,hg,he⟩ := h.exchange hx.2 (r.sub hz) hu
      (fun e => hx.2 (r.fixed _ hz _ e.symm))
      (fun y hy e => hmove.1 (f y) (Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset _ _).mpr e,hy⟩,rfl⟩)) (fun y _ => hmove.2 y)
    exact ih (r.consume hz he) hg (by rw [Finset.card_insert_of_notMem hx.2]; omega)

end Papers.Paper01.KimLiu
