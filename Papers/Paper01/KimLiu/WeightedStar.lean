module

public import Papers.Paper01.KimLiu.CommonChoices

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

/-- Place a center and some of its neighbors. Every neighbor has at most
    d-2 predecessors among the other neighbors, so the center and the
    requested new image still fit within d simultaneous constraints. -/
theorem weighted_star (hd : H.maxDegree ≤ d) (hx : x ∈ flex d H)
    (hf : x ∉ reach H S 2) (hs : Placement H G S f) (hg : Spacious G d L l K)
    (hb : S.card+d+1 ≤ L) (hp : ∀ j ∈ I, 0 ≤ p j)
    (hh : ∀ j ∈ I, (R' j).card ≤ d)
    (hu : U ⊆ H.neighborFinset x) :
    ∃ g, Placement H G (insert x (U ∪ S)) g ∧ (∀ y ∈ S, g y = f y) ∧
      ∃ J' ⊆ I, (∀ j ∈ J', (∀ w ∈ R' j, G.Adj (g x) w) ∧
        ∀ y ∈ U, G.Adj (a j) (g y)) ∧
        ∑ j ∈ I, p j ≤ (K:ℝ)^(U.card+1)*∑ j ∈ J', p j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hne
    · have sep := separated hf (Draws.mem_zone.mpr (Or.inl rfl))
      obtain ⟨w,hw,J',hJ,hw',he⟩ := hg.choose (Z := S.image f)
        (Finset.card_image_le.trans (by omega)) hp hh
      obtain ⟨g,hg,hx',hg'⟩ := hs.put sep.1 hw (fun y hy e => (sep.2 _ hy e).elim)
      rw [Finset.empty_union,Finset.card_empty,zero_add,pow_one]
      exact ⟨g,hg,hg',J',hJ,fun j hj => ⟨by rw [hx'];exact hw' _ hj,by simp⟩,he⟩
    obtain ⟨y,hy,ht⟩ := flex_peel hd hx hu hne
    obtain ⟨g,hg',he,J',hJ,hf',hc⟩ := ih _ (Finset.erase_ssubset hy)
      ((Finset.erase_subset _ _).trans hu)
    let A := insert x (U.erase y ∪ S)
    let Y := H.neighborFinset y ∩ U.erase y
    have hyx := (H.mem_neighborFinset _ _).mp (hu hy)
    have sep := separated hf (Draws.mem_zone.mpr (Or.inr hyx))
    have hya : y ∉ A := by simp [A,hyx.ne.symm,sep.1]
    have hsz : (A.image g).card ≤ L := by
      have h₁ := (Finset.card_le_card hu).trans ((H.degree_le_maxDegree x).trans hd)
      have h₂ := Finset.card_erase_add_one hy
      apply Finset.card_image_le.trans
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt
        (Finset.card_union_le _ _) (by omega)))
    let M := insert (g x) (Y.image g)
    have hmc : M.card+1 ≤ d := (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le (s := Y) (f := g))))).trans ht
    let D := Finset.univ \ A.image g
    let M' j := insert (a j) M
    have hcm (j) : l ≤ (commonIn G (M' j) D).card :=
      hg.common _ hsz _ ((Finset.card_insert_le _ _).trans hmc)
    obtain ⟨w,hw,J'',hJ',hw',hc'⟩ := weighted_hit
      (Finset.card_pos.mp (hg.many.trans_le (hg.common _ hsz M (by omega)))) hg.many
      ((Finset.card_le_univ _).trans hg.scale)
      (fun j hj => hp j (hJ hj)) (fun j => commonIn G (M' j) D)
      (fun j _ v hv => mem_commonIn.mpr ⟨(mem_commonIn.mp hv).1,fun u hu =>
        (mem_commonIn.mp hv).2 u (Finset.mem_insert_of_mem hu)⟩) (fun j _ => hcm j)
    obtain ⟨hw,had⟩ := mem_commonIn.mp hw
    have hwg (v) (hv : v ∈ A) (e : H.Adj y v) : G.Adj w (g v) := by
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact had _ (Finset.mem_insert_self _ _)
      rcases Finset.mem_union.mp hv with hv|hv
      · exact had _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e,hv⟩,rfl⟩))
      exact (sep.2 _ hv e).elim
    obtain ⟨g',hg'',hwg',he'⟩ := hg'.put hya (Finset.mem_sdiff.mp hw).2 hwg
    have heq : insert y A = insert x (U ∪ S) := by
      rw [show insert y A = insert x (insert y (U.erase y ∪ S)) from Finset.insert_comm _ _ _,
        ← Finset.insert_union,Finset.insert_erase hy]
    rw [heq] at hg''
    refine ⟨g',hg'',fun v hv => (he' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ hv))).trans (he _ hv),J'',hJ'.trans hJ,fun j hj => ?_,?_⟩
    obtain ⟨hc₀,hc₁⟩ := hf' j (hJ' hj)
    refine ⟨by rw [he' _ (Finset.mem_insert_self _ _)];exact hc₀,fun v hv => ?_⟩
    by_cases hev : v = y
    · rw [hev,hwg']
      exact ((mem_commonIn.mp (hw' j hj)).2 _ (Finset.mem_insert_self _ _)).symm
    have hve := Finset.mem_erase.mpr ⟨hev,hv⟩
    rw [he' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hve))]
    exact hc₁ _ hve
    apply hc.trans
    rw [Finset.card_erase_add_one hy,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc' (by positivity)

end Papers.Paper01.KimLiu
