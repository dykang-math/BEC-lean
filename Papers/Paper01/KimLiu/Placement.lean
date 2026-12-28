module

public import Papers.Paper01.KimLiu.FewProof

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- An embedding on a specified subset. Its off-domain values are ignored. -/
structure Placement {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W)
    (S : Finset V) (f : V → W) : Prop where
  inj : Set.InjOn f S
  adj : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj (f x) (f y)

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

theorem Placement.restrict (h : Placement H G S f) (ht : T ⊆ S)
    (he : ∀ x ∈ T, g x = f x) : Placement H G T g := by
  refine ⟨fun x hx y hy e => h.inj (ht hx) (ht hy) ?_,fun x hx y hy edge => ?_⟩
  · rwa [he x hx,he y hy] at e
  rw [he x hx,he y hy]
  exact h.adj _ (ht hx) _ (ht hy) edge

theorem Placement.enlarge (h : Placement H G S f)
    (hf : ∀ y ∈ S, g y = f y) (hu : g x ∉ S.image f)
    (ha : ∀ y ∈ S, H.Adj x y → G.Adj (g x) (f y)) :
    Placement H G (insert x S) g := by
  refine ⟨?_,?_⟩
  · intro y hy' z hz' he
    rcases Finset.mem_insert.mp hy' with rfl|hy <;>
      rcases Finset.mem_insert.mp hz' with rfl|hz
    · rfl
    · exact False.elim (hu (Finset.mem_image.mpr ⟨z,hz,(hf z hz).symm.trans he.symm⟩))
    · exact False.elim (hu (Finset.mem_image.mpr ⟨y,hy,(hf y hy).symm.trans he⟩))
    rw [hf _ hy,hf _ hz] at he
    exact h.inj hy hz he
  intro y hy' z hz' he
  rcases Finset.mem_insert.mp hy' with rfl|hy <;>
    rcases Finset.mem_insert.mp hz' with rfl|hz
  · exact (he.ne rfl).elim
  · rw [hf _ hz]
    exact ha _ hz he
  · rw [hf _ hy]
    exact (ha _ hy he.symm).symm
  rw [hf _ hy,hf _ hz]
  exact h.adj _ hy _ hz he

/-- One fresh image frees a center's old image for a new guest vertex. -/
theorem Placement.exchange (h : Placement H G S f) (hx : x ∉ S) (hz : z ∈ S)
    (hu : u ∉ S.image f) (hne : ¬ H.Adj x z)
    (ha : ∀ y ∈ S, H.Adj x y → G.Adj (f z) (f y))
    (hb : ∀ y ∈ S, H.Adj z y → G.Adj u (f y)) :
    ∃ g, Placement H G (insert x S) g ∧ ∀ y ∈ S, y ≠ z → g y = f y := by
  let g := Function.update (Function.update f z u) x (f z)
  have he (y) (hy : y ∈ S) (hne : y ≠ z) : g y = f y := by
    simp [g,show y ≠ x from fun e => hx (e ▸ hy),hne]
  have gx : g x = f z := by simp [g]
  have gz : g z = u := by simp [g,show z ≠ x from fun e => hx (e ▸ hz)]
  have hs := Finset.erase_subset z S
  have h₀ := h.restrict hs (fun y hy => he _ (hs hy) (Finset.mem_erase.mp hy).1)
  have h₁ : Placement H G S g := by
    rw [← Finset.insert_erase hz]
    refine h₀.enlarge (fun _ _ => rfl) ?_ (fun y hy e => ?_)
    · rw [gz]
      intro h'
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h'
      rw [he _ (hs hy) (Finset.mem_erase.mp hy).1] at e
      exact hu (Finset.mem_image.mpr ⟨y,hs hy,e⟩)
    rw [gz,he _ (hs hy) (Finset.mem_erase.mp hy).1]
    exact hb _ (hs hy) e
  refine ⟨g,h₁.enlarge (fun _ _ => rfl) ?_ ?_,he⟩
  · rw [gx]
    intro h'
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h'
    by_cases ey : y = z
    · rw [ey,gz] at e
      exact hu (Finset.mem_image.mpr ⟨z,hz,e.symm⟩)
    rw [he _ hy ey] at e
    exact ey (h.inj hy hz e)
  intro y hy e
  rw [gx,he _ hy (fun eq => hne (eq ▸ e))]
  exact ha y hy e

end Papers.Paper01.KimLiu
