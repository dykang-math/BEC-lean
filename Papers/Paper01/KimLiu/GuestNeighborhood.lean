module

public import Papers.Paper01.KimLiu.CenterReserve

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

/-- Closed one-step expansion, iterated for a fixed number of steps. -/
def reach (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : ℕ → Finset V
  | 0 => S
  | r+1 => (reach H S r).biUnion (Draws.zone H)

theorem mem_reach : x ∈ reach H S (r+1) ↔ ∃ y ∈ reach H S r, x = y ∨ H.Adj y x := by
  simp only [reach,Finset.mem_biUnion,Draws.mem_zone]

theorem reach_step (h : x ∈ reach H S r) : x ∈ reach H S (r+1) :=
  mem_reach.mpr ⟨x,h,Or.inl rfl⟩

theorem reach_adj (h : x ∈ reach H S r) (e : H.Adj x y) : y ∈ reach H S (r+1) :=
  mem_reach.mpr ⟨x,h,Or.inr e⟩

theorem reach_mono (h : r ≤ k) : reach H S r ⊆ reach H S k := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact fun _ hx => reach_step (ih hx)

theorem reach_card (h : H.maxDegree ≤ d) (S : Finset V) (r : ℕ) :
    (reach H S r).card ≤ S.card*(d+1)^r := by
  induction r with
  | zero => simp [reach]
  | succ r ih =>
    rw [reach,pow_succ,← mul_assoc]
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (fun x (_ : x ∈ reach H S r) =>
      show (Draws.zone H x).card ≤ d+1 by rw [Draws.card_zone]; exact Nat.succ_le_succ ((H.degree_le_maxDegree _).trans h))).trans
      (by rw [Finset.sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ ih)

theorem separated (hx : x ∉ reach H S 2) (hy : y ∈ Draws.zone H x) :
    y ∉ S ∧ ∀ z ∈ S, ¬ H.Adj y z := by
  have h₁ : y ∉ reach H S 1 := fun h => hx (mem_reach.mpr
    ⟨y,h,Draws.mem_zone.mp (Draws.zone_comm.mp hy)⟩)
  exact ⟨fun h => h₁ (reach_step (r := 0) h),fun z hz e =>
    h₁ (reach_adj (r := 0) hz e.symm)⟩

/-- Even inside a smaller set there is a vertex with at most d-2 other
    neighbors. For a set of size d we exploit a missing edge. -/
theorem flex_peel (hd : H.maxDegree ≤ d) (hx : x ∈ flex d H)
    (hu : U ⊆ H.neighborFinset x) (hs : U.Nonempty) :
    ∃ y ∈ U, ((H.neighborFinset y) ∩ U.erase y).card + 2 ≤ d := by
  have hn := (Finset.card_le_card hu).trans ((H.degree_le_maxDegree x).trans hd)
  have he : ∃ y ∈ U, (U.card = d → ∃ z ∈ U, y ≠ z ∧ ¬ H.Adj y z) := by
    by_cases h : U.card = d
    · have h₀ := Finset.eq_of_subset_of_card_le hu
        ((H.degree_le_maxDegree x).trans (hd.trans h.ge))
      subst U
      rcases flex_pair hd hx with h₁|⟨y,z,hy,hz,hne,h₁⟩
      · rw [H.card_neighborFinset_eq_degree] at h; omega
      exact ⟨y,(H.mem_neighborFinset _ _).mpr hy,fun _ =>
        ⟨z,(H.mem_neighborFinset _ _).mpr hz,hne,h₁⟩⟩
    obtain ⟨y,hy⟩ := hs
    exact ⟨y,hy,fun e => (h e).elim⟩
  obtain ⟨y,hy,he⟩ := he
  refine ⟨y,hy,?_⟩
  have hs' : H.neighborFinset y ∩ U.erase y ⊆ U.erase y := Finset.inter_subset_right
  have hc := Finset.card_erase_add_one hy
  rcases hn.eq_or_lt with h|h
  · obtain ⟨z,hz,hne,hz'⟩ := he h
    have hlt := Finset.card_lt_card (show H.neighborFinset y ∩ U.erase y ⊂ U.erase y from
      ⟨hs',fun hs'' => hz' ((H.mem_neighborFinset _ _).mp
        (Finset.mem_inter.mp (hs'' (Finset.mem_erase.mpr ⟨hne.symm,hz⟩))).1)⟩)
    omega
  have := Finset.card_le_card hs'
  omega

end Papers.Paper01.KimLiu
