module

public import Papers.Paper01.KimLiu.SampleBudget

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

variable [Nonempty I] {s p a l : ℕ}

variable {J M Z F : ℕ}

/-- Uniformize over the bounded range of possible regularity partitions. -/
theorem finite_threshold (K : ℕ) {Q : ℕ → ℕ → Prop}
    (h : ∀ k, 0 < k → ∃ N, ∀ n ≥ N, Q k n) :
    ∃ N, ∀ k, 0 < k → k ≤ K → ∀ n ≥ N, Q k n := by
  induction K with
  | zero => exact ⟨0,fun _ hk hk' => by omega⟩
  | succ K ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h (K+1) (Nat.succ_pos _)
    refine ⟨max N M,fun k hk hk' n hn => ?_⟩
    rcases hk'.eq_or_lt with rfl|hlt
    · exact hM n ((le_max_right _ _).trans hn)
    exact hN k hk (by omega) n ((le_max_left _ _).trans hn)

/-- For a positive fraction of flexible vertices, extend any sufficiently
    light assignment of the frontier to a balanced homomorphism. The
    accepted initial density is fixed before the bound on the cluster count. -/
theorem BalanceScale.extension (b : BalanceScale d Z J M r δ) (hz : 0 < Z) (K : ℕ) :
    ∃ N : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] [Nonempty I],
    ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (R : SimpleGraph I) (m : ℕ),
    N ≤ Fintype.card V → Fintype.card I ≤ K →
    H.maxDegree ≤ d → Fintype.card V ≤ Z*(KimLiu.flex d H).card →
    ClusterRange d (Fintype.card I) m δ → (∀ i T, miss R i T ≤ m) →
    ∀ (S : Finset V) (f : V → I), M*S.card ≤ Fintype.card V →
    HomOn H R (anchors H S) f →
    (∀ i, (population (anchors H S) f {i}:ℝ) ≤ (Fintype.card V:ℝ)/(4*Fintype.card I)) →
    ∃ g, HomOn H R (Finset.univ \ S) g ∧ (∀ x ∈ anchors H S, g x = f x) ∧
      ∀ i, (population (Finset.univ \ S) g {i}:ℝ) ≤
        ((Fintype.card V - S.card:ℕ):ℝ)/Fintype.card I + drift K d r := by
  obtain ⟨N,hN⟩ := finite_threshold K b.budget
  refine ⟨N,?_⟩
  intro V I _ _ _ H _ R m hn hk hd hf c hm S f hs ha hu
  obtain ⟨e,hw⟩ := hN _ Fintype.card_pos hk _ hn _ hs
  obtain ⟨P,hp,hP⟩ := scattered_centers hd (b.center_count hs hf hz)
  obtain ⟨Y,key,hy⟩ := hP.seeds hd
  have h : SeedPartition H S (anchors H S) P Y
      (Finset.univ \ (reach H S 1 ∪ Y)) key d := ⟨hy,rfl,rfl⟩
  rw [← hp] at hw
  obtain ⟨g,hg,hg',hg''⟩ := h.balance hd c hm ha hu hw
  refine ⟨g,hg,hg',fun i => (hg'' i).trans (add_le_add le_rfl (Nat.cast_le.mpr ?_))⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)

end Papers.Paper01.KimLiu
