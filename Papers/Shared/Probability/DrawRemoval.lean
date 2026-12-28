module

public import Papers.Shared.Probability.IndependentDraw

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x v : V} {W S Z : Finset V} {m j h k : ℕ} {b : ℕ → ℝ} {r : ℝ}

omit [Fintype V] in
theorem removal_set {D C : Finset V} (hz : Z ⊆ W) (hd : D ⊆ Z) (hc : C.card ≤ D.card) :
    ∃ S : Finset V, (W \ Z) \ C ⊆ S ∧ S ⊆ W \ C ∧ S ∩ Z ⊆ D ∧
      S.card = W.card-Z.card := by
  have ha : (W \ Z) \ C ⊆ W \ (C ∪ (Z \ D)) := by
    intro x hx
    simp only [Finset.mem_sdiff,Finset.mem_union] at hx ⊢
    exact ⟨hx.1.1,fun hh => hx.1.2 (hh.resolve_left hx.2).1⟩
  have hl := Finset.card_le_card
    (show (W \ Z) \ C ⊆ W \ Z from Finset.sdiff_subset)
  rw [Finset.card_sdiff_of_subset hz] at hl
  have hu : W.card-Z.card ≤ (W \ (C ∪ (Z \ D))).card := by
    have hh := Finset.card_le_card_sdiff_add_card (s := W) (t := C ∪ (Z \ D))
    have hj := Finset.card_union_le C (Z \ D)
    have hk := Finset.card_sdiff_add_card_eq_card hd
    omega
  obtain ⟨S,hs,ht,he⟩ := Finset.exists_subsuperset_card_eq ha hl hu
  refine ⟨S,hs,ht.trans (Finset.sdiff_subset_sdiff_right W Finset.subset_union_left),?_,he⟩
  intro x hx
  obtain ⟨hx,hz⟩ := Finset.mem_inter.mp hx
  by_contra h
  exact (Finset.mem_sdiff.mp (ht hx)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz,h⟩))

omit [DecidableRel G.Adj] in
theorem Valid.widen {p : Law (Fin j → V)} (hp : Valid G S b p) (hs : S ⊆ W) :
    Valid G W b p := by
  refine ⟨fun w hw => ?_,hp.cap⟩
  have hh := hp.clean w hw
  exact ⟨fun i => hs (hh.mem i),hh.inj,hh.free⟩

/-- A recursive draw exists from any subset of the given size. -/
def Available (G : SimpleGraph V) (W : Finset V) (b : ℕ → ℝ) (j m : ℕ) (r : ℝ) :=
  ∀ S ⊆ W, S.card = m → ∃ p : Law (Fin j → V), Fair G S b r p

/-- Mix over the possible extra deletions after committing to the first vertex. -/
theorem thin_tail (hz : Z ⊆ W) (hk : 0 < k) (hle : k ≤ Z.card)
    (hc : (zone G v).card ≤ k) (hr : 0 ≤ r) (ha : Available G W b j (W.card-Z.card) r) :
    ∃ q : Law (Fin j → V), Valid G (W \ zone G v) b q ∧
      (∀ x ∈ Z, inclusion q x ≤ r * (k/Z.card)) ∧
      (∀ x ∈ W \ Z, x ∉ zone G v → inclusion q x = r) := by
  obtain ⟨p,hp⟩ := fair_subset hk hle
  have hex (D : ↥(Z.powersetCard k)) :
      ∃ q : Law (Fin j → V), Valid G (W \ zone G v) b q ∧
        (∀ x ∈ Z, inclusion q x ≤ r * flag (x ∈ D.val)) ∧
        (∀ x ∈ W \ Z, x ∉ zone G v → inclusion q x = r) := by
    obtain ⟨hd,he⟩ := Finset.mem_powersetCard.mp D.property
    obtain ⟨S,hs,ht,hu,hh⟩ := removal_set hz hd (hc.trans_eq he.symm)
    obtain ⟨q,hq⟩ := ha S (ht.trans Finset.sdiff_subset) hh
    refine ⟨q,hq.toValid.widen ht,?_,fun x hx hn => hq.eq x (hs (Finset.mem_sdiff.mpr ⟨hx,hn⟩))⟩
    intro x hx
    by_cases hxs : x ∈ S
    · simp [hq.eq x hxs,flag,hu (Finset.mem_inter.mpr ⟨hxs,hx⟩)]
    rw [hq.toValid.outside hxs]
    exact mul_nonneg hr (flag_nonneg _)
  choose q hq hlo hhi using hex
  refine ⟨p.mix q,Valid.mix hq p,?_,?_⟩
  · intro x hx
    rw [inclusion,Law.mix_prob,← hp x hx,Law.prob,← p.avg_mul]
    exact p.avg_mono (fun D _ => hlo D x hx)
  intro x hx hn
  rw [inclusion,Law.mix_prob]
  exact (p.avg_congr (g := fun _ => r) (fun D _ => hhi D x hx hn)).trans (p.avg_const r)

end Papers.Shared.Draws
