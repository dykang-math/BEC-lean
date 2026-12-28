module

public import Papers.Shared.Probability.AvoidBijection
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x v : V} {W S Z : Finset V} {m j h k : ℕ} {b : ℕ → ℝ} {r : ℝ}

/-- The final pair is a uniform vertex followed by its image under a
permutation avoiding all closed neighborhoods. -/
theorem fair_pair (hw : 0 < W.card)
    (hc : ∀ x ∈ W, (zone G x).card + G.cliqueNum < W.card)
    (hr : W.card*r = 2) : ∃ p : Law (Fin 2 → V), Fair G W b r p := by
  obtain ⟨e,he⟩ := avoid_bijection hc
  let d := fun x : ↥W => prepend x.val (fun _ : Fin 1 => (e x).val)
  have hclean (x : ↥W) : Clean G W (d x) := by
    have ha : Clean G (W \ zone G x.val) (fun _ : Fin 1 => (e x).val) :=
      ⟨fun _ => Finset.mem_sdiff.mpr ⟨(e x).property,he x⟩,fun _ _ _ => Subsingleton.elim ..,
        fun _ _ => G.loopless.irrefl _⟩
    exact ha.cons x.property (Finset.Subset.refl _)
  refine ⟨(flat hw).push d,⟨?_,?_⟩,?_⟩
  · intro w ht
    obtain ⟨x,_,rfl⟩ := Law.push_support ht
    exact hclean x
  · intro i hi
    unfold remain at hi
    omega
  intro v hv
  let z : ↥W := ⟨v,hv⟩
  have heq (x : ↥W) : flag (chosen v (d x)) =
      flag (x.val = v) + flag (x.val = (e.symm z).val) := by
    have hh : (e x).val = v ↔ x.val = (e.symm z).val := by
      change (e x).val = z.val ↔ _
      rw [Subtype.val_inj,← e.eq_symm_apply,Subtype.val_inj]
    have ha : chosen v (d x) ↔ x.val = v ∨ x.val = (e.symm z).val := by
      rw [← hh]
      simp [d,chosen_prepend,show chosen v (fun _ : Fin 1 => (e x).val) ↔ (e x).val = v
        by simp [chosen,eq_comm]]
    have hn : (e x).val ≠ x.val := fun hf => he x (mem_zone.mpr (Or.inl hf))
    by_cases hx : x.val = v
    · have hh' : x.val ≠ (e.symm z).val := fun ht => hn ((hh.mpr ht).trans hx.symm)
      simp [flag,ha,hx,show v ≠ (e.symm z).val from hx ▸ hh']
    simp [flag,ha,hx]
  rw [inclusion,Law.push_prob,Law.prob]
  apply Eq.trans ((flat hw).avg_congr (fun x _ => heq x))
  rw [Law.avg_add]
  change (flat hw).prob (fun x => x.val = v) +
    (flat hw).prob (fun x => x.val = (e.symm z).val) = r
  rw [flat_point hw hv,flat_point hw (e.symm z).property]
  apply mul_left_cancel₀ (Nat.cast_pos.mpr hw : (0:ℝ) < W.card).ne'
  rw [mul_add,mul_inv_cancel₀ (Nat.cast_pos.mpr hw).ne',hr]
  norm_num

end Papers.Shared.Draws
