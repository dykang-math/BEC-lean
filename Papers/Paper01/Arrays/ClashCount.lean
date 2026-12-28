module

public import Papers.Paper01.Arrays.SwitchLoss
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}

  {u v : Switch P X} {D : Menu P X}

theorem Clash.cons {U : Finset (P × X)} (h : Clash A (insert e U) (insert e U)) :
    (∃ i ∈ U, i ∈ A.I e) ∨ Clash A U U := by
  obtain ⟨i,hi,k,hk⟩ := h
  obtain ⟨hc,hk⟩ := Finset.mem_inter.mp hk
  rcases Finset.mem_insert.mp hi with rfl|hi' <;>
    rcases Finset.mem_insert.mp hk with rfl|hk'
  · exact ((A.separate hc).1 rfl).elim
  · exact .inl ⟨k,hk',hc⟩
  · exact .inl ⟨i,hi',A.symm hc⟩
  exact .inr ⟨i,hi',k,Finset.mem_inter.mpr ⟨hc,hk'⟩⟩

theorem Clash.four (h : Clash A {e,f,g,a} {e,f,g,a}) :
    f ∈ A.I e ∨ g ∈ A.I e ∨ a ∈ A.I e ∨ g ∈ A.I f ∨ a ∈ A.I f ∨ g ∈ A.I a := by
  rcases h.cons with ⟨i,hi,hc⟩|hh
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact .inl hc
    · exact .inr (.inl hc)
    · exact .inr (.inr (.inl hc))
  refine .inr (.inr (.inr ?_))
  rcases hh.cons with ⟨i,hi,hc⟩|hh
  · rcases Finset.mem_insert.mp hi with rfl|hi
    · exact .inl hc
    rw [Finset.mem_singleton.mp hi] at hc
    exact .inr (.inl hc)
  refine .inr (.inr ?_)
  rcases hh.cons with ⟨i,hi,hc⟩|⟨i,hi,k,hk⟩
  · rw [Finset.mem_singleton.mp hi] at hc
    exact A.symm hc
  obtain ⟨hc,hk⟩ := Finset.mem_inter.mp hk
  exact ((A.separate hc).1 (congrArg Prod.fst
    ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm))).elim

/-- The two within-group pairs freeze the outer entries; the four cross
pairs freeze the first and the middle entry. -/
theorem Built.clash_bound (h : Built D A M j e t ζ ζ')
    (hm : matching L M) (hv : M ⊆ entries L) (h₄ : A4 A q) :
    tally D.raw (fun u => Clash A (added e u) (added e u)) ≤
      6 * ((size L j : ℝ)^2 * (q ^ 100 * size L j)) := by
  let k₁ := fun u : Switch P X => (u.first,u.last)
  let k₂ := fun u : Switch P X => (u.first,u.mid)
  have hk₁ : ∀ v, k₁ v ∈ removed v ×ˢ removed v := by simp [k₁,removed]
  have hk₂ : ∀ v, k₂ v ∈ removed v ×ˢ removed v := by simp [k₂,removed]
  let x₁ := fun u : Switch P X => joinEntry e u.first
  let x₂ := fun u : Switch P X => joinEntry u.first u.mid
  let x₃ := fun u : Switch P X => joinEntry u.mid u.last
  let x₄ := fun u : Switch P X => joinEntry u.last e
  have h₁ : ∀ v, x₁ v ∈ added e v := by simp [x₁,added]
  have h₂ : ∀ v, x₂ v ∈ added e v := by simp [x₂,added]
  have h₃ : ∀ v, x₃ v ∈ added e v := by simp [x₃,added]
  have h₄' : ∀ v, x₄ v ∈ added e v := by simp [x₄,added]
  have hx : ∀ u v, k₁ u = k₁ v → x₁ u = x₁ v :=
    fun _ _ h => congrArg (joinEntry e) (Prod.mk.inj h).1
  have hy : ∀ u v, k₁ u = k₁ v → x₄ u = x₄ v :=
    fun _ _ h => congrArg (fun a => joinEntry a e) (Prod.mk.inj h).2
  have hp : ∀ u v, k₂ u = k₂ v → x₁ u = x₁ v :=
    fun _ _ h => congrArg (joinEntry e) (Prod.mk.inj h).1
  have hr : ∀ u v, k₂ u = k₂ v → x₂ u = x₂ v :=
    fun _ _ h => congrArg (fun a => joinEntry a.1 a.2) h
  have hi₃ : ∀ u ∈ D.raw, ∀ v ∈ D.raw, k₂ u = k₂ v → x₃ u = x₃ v → u = v := by
    intro u hu v hv' he hx
    exact Switch.eq_parts (Prod.mk.inj he).1 (Prod.mk.inj he).2
      (hm.inj_fst hv (h.in_M hu).2.2 (h.in_M hv').2.2 (by have heq := congrArg Prod.fst hx; exact heq))
  have hi₄ : ∀ u ∈ D.raw, ∀ v ∈ D.raw, k₂ u = k₂ v → x₄ u = x₄ v → u = v := by
    intro u hu v hv' he hx
    exact Switch.eq_parts (Prod.mk.inj he).1 (Prod.mk.inj he).2
      (hm.inj_snd hv (h.in_M hu).2.2 (h.in_M hv').2.2 (by have heq := congrArg Prod.snd hx; exact heq))
  have ha := h.clash_cost hm hv h₄ k₁ x₁ x₂ hk₁ h₁ h₂ hx (by
    intro u hu v hv' he hx
    exact Switch.eq_parts (Prod.mk.inj he).1
      (hm.inj_fst hv (h.in_M hu).2.1 (h.in_M hv').2.1 (by have heq := congrArg Prod.fst hx; exact heq)) (Prod.mk.inj he).2)
  have hb := h.clash_cost hm hv h₄ k₂ x₁ x₃ hk₂ h₁ h₃ hp hi₃
  have hc := h.clash_cost hm hv h₄ k₂ x₁ x₄ hk₂ h₁ h₄' hp hi₄
  have hd := h.clash_cost hm hv h₄ k₂ x₂ x₃ hk₂ h₂ h₃ hr hi₃
  have he := h.clash_cost hm hv h₄ k₂ x₂ x₄ hk₂ h₂ h₄' hr hi₄
  have hf := h.clash_cost hm hv h₄ k₁ x₄ x₃ hk₁ h₄' h₃ hy (by
    intro u hu v hv' he hx
    exact Switch.eq_parts (Prod.mk.inj he).1
      (hm.inj_snd hv (h.in_M hu).2.1 (h.in_M hv').2.1 (by have heq := congrArg Prod.snd hx; exact heq)) (Prod.mk.inj he).2)
  have hu := tally_or ha (tally_or hb (tally_or hc (tally_or hd (tally_or he hf))))
  apply le_trans _ (hu.trans_eq (by ring))
  exact tally_mono fun _ _ hcl => Clash.four hcl

end Papers.Paper01.Arrays
