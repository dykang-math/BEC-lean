module

public import Papers.Paper01.KimLiu.WeightedStar

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Each bookmark remembers the placement on its own closed neighborhood.
    Changes elsewhere do not affect any of its test results. -/
structure Booked {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W)
    (d : ℕ) (Q : Finset (V × (V → W))) (S : Finset V) (f : V → W) : Prop where
  placed : Placement H G S f
  small : S.card ≤ (d+1)*Q.card
  different : Set.InjOn Prod.fst (Q : Set (V × (V → W)))
  recorded : ∀ b ∈ Q, ∀ y, y = b.1 ∨ H.Adj b.1 y → y ∈ S ∧ f y = b.2 y
  stable : ∀ b ∈ Q, ∀ c ∈ Q, ¬ H.Adj b.1 c.1

def accepts {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W)
    (b : V × (V → W)) (i : W × Finset W) : ℝ :=
  if CanMove H G b.2 b.1 i then 1 else 0

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

variable {Q : Finset (V × (V → W))} {b : V × (V → W)}

theorem Booked.center (h : Booked H G d Q S f) (hb : b ∈ Q) : b.1 ∈ S :=
  (h.recorded b hb _ (Or.inl rfl)).1

theorem Booked.enlarge [Fintype V] [DecidableRel H.Adj] (h : Booked H G d Q S f)
    (hd : H.maxDegree ≤ d) (hx : x ∉ reach H S 2) (he : ∀ y ∈ S, g y = f y)
    (hp : Placement H G (insert x (H.neighborFinset x ∪ S)) g) :
    (x,g) ∉ Q ∧ Booked H G d (insert (x,g) Q) (insert x (H.neighborFinset x ∪ S)) g := by
  obtain ⟨hxn,hxf⟩ := separated hx (Draws.mem_zone.mpr (Or.inl rfl))
  have h₀ : (x,g) ∉ Q := fun hb => hxn (h.center hb)
  refine ⟨h₀,hp,?_,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem h₀,mul_add,mul_one]
    apply (Finset.card_insert_le _ _).trans
    have := h.small
    have hn := Finset.card_union_le (H.neighborFinset x) S
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hn
    have := (H.degree_le_maxDegree x).trans hd
    omega
  · intro b hb c hc e
    rcases Finset.mem_insert.mp hb with rfl|hb <;>
      rcases Finset.mem_insert.mp hc with rfl|hc
    · rfl
    · change x = c.1 at e
      exact False.elim (hxn (e.symm ▸ h.center hc))
    · change b.1 = x at e
      exact False.elim (hxn (e ▸ h.center hb))
    exact h.different hb hc e
  · intro b hb y hy
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ⟨Finset.mem_insert.mpr (hy.imp_right (fun e => Finset.mem_union_left _
        ((H.mem_neighborFinset _ _).mpr e))),rfl⟩
    obtain ⟨hy,hy'⟩ := h.recorded _ hb _ hy
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hy),(he y hy).trans hy'⟩
  intro b hb c hc
  rcases Finset.mem_insert.mp hb with rfl|hb <;>
    rcases Finset.mem_insert.mp hc with rfl|hc
  · exact fun e => e.ne rfl
  · exact hxf _ (h.center hc)
  · exact fun e => hxf _ (h.center hb) e.symm
  exact h.stable _ hb _ hc

theorem Booked.reserve [Fintype W] (h : Booked H G d Q S f)
    (hh : ∀ i ∈ requests (Finset.univ : Finset W) (d+1),
      (k:ℝ) ≤ ∑ b ∈ Q, accepts H G b i) :
    Reserve H G S (Q.image Prod.fst) f d k := by
  refine ⟨?_,?_,?_,fun v T ht => ?_⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact h.center hb
  · intro y hy z e
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (h.recorded b hb _ (Or.inr e)).1
  · intro y hy z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact h.stable _ hb _ hc
  have hm := hh (v,T) (mem_requests.mpr
    ⟨Finset.mem_univ _,Finset.subset_univ _,Nat.lt_succ_of_le ht⟩)
  unfold accepts at hm
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hm
  let B := Q.filter fun b => CanMove H G b.2 b.1 (v,T)
  have he : k ≤ B.card := by exact_mod_cast hm
  have hi : Set.InjOn Prod.fst (B : Set (V × (V → W))) :=
    fun _ hb _ hc => h.different (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1
  rw [← Finset.card_image_of_injOn hi] at he
  refine he.trans (Finset.card_le_card (fun y hy => ?_))
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb,hc.congr
    (h.recorded b hb _ (Or.inl rfl)).2 fun z hz => (h.recorded b hb _ (Or.inr hz)).2⟩

end Papers.Paper01.KimLiu
