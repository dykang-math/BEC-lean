module

public import Papers.Shared.GraphTheory.RepairCounts

@[expose] public section

noncomputable section

namespace Papers.Shared.Relabel

open scoped Classical

variable {I J : Type*} [Fintype I] {B : I → I → Prop} {D A : SimpleGraph I}
  {F : Finset I} {n : I → ℕ} {e : Equiv.Perm I} {i j : I}

/-- Assign labels in equal-size pools, fixing the complement of F.
Every allowed swap creates two safe endpoints and preserves every safe object. -/
theorem Costs.assign {c d g : ℝ} (h : Costs B D A c d g)
    (hb : ∀ i ∈ F, 2*c+d+2*d*g < ((peers F n i).card:ℝ))
    (h₁ : ∀ i ∉ F, ¬ B i i)
    (h₂ : ∀ i ∉ F, ∀ j ∉ F, D.Adj i j → ¬ A.Adj i j) :
    ∃ e : Equiv.Perm I, Moves F n e ∧ ∀ i, Safe B D A e i := by
  let R := Finset.univ.filter (Moves F n)
  have hr : R.Nonempty := ⟨Equiv.refl I,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun _ _ => rfl,fun _ => rfl⟩⟩
  obtain ⟨e,he,hm⟩ := R.exists_max_image (fun e => (Good B D A e).card) hr
  have ht := (Finset.mem_filter.mp he).2
  have hs : ∀ i ∈ F, Safe B D A e i := by
    intro i hi
    obtain ⟨j,hj,hn,hf⟩ := h.exists_repair e i (hb i hi)
    have hu := hm (flipAt e i j) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ht.flip hi hj hn⟩)
    by_contra hbad
    exact hu.not_gt (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hf.monotone).mpr
      ⟨i,mem_good.mpr hf.targets.1,mt mem_good.mp hbad⟩))
  refine ⟨e,ht,fun i => ?_⟩
  by_cases hi : i ∈ F
  · exact hs i hi
  refine ⟨by rw [ht.1 i hi]; exact h₁ i hi,fun j hj => ?_⟩
  by_cases h' : j ∈ F
  · exact fun ha => (hs j h').2 i hj.symm ha.symm
  rw [ht.1 i hi,ht.1 j h']
  exact h₂ i hi j h' hj

end Papers.Shared.Relabel
