module

public import Papers.Paper01.KimLiu.HostSurplus
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Exact counts, with no real-valued smallness hypothesis. -/
structure Counts {W I : Type} [Fintype W] [Fintype I] (c : W → Option I)
    (d t m p N : ℕ) (f : Option I → ℕ) : Prop where
  order : (d+1)*N + ∑ i, f i = Fintype.card W
  small : ∑ i, f i ≤ p
  demand : ∀ i, quota t i = 1 → min m (cell c i).card ≤ N + f i

def Preserved {W I : Type} [Fintype W] [Fintype I] (G : SimpleGraph W)
    (c : W → Option I) (d h N : ℕ) (f : Option I → ℕ) : Prop :=
  ∃ Z : Finset W, Z.card + ∑ i, f i ≤ h ∧
    ∀ D : Finset W, Disjoint D Z → (∀ i, load c D i = f i) →
      Factor G (Finset.univ \ D) (d+1) N

/-- Remaining obligation in the small flexible part case. -/
def DeletionTheorem (d : ℕ) : Prop :=
  ∀ Z : ℕ, 0 < Z → ∃ C : ℕ,
    ∀ (W I : Type) [Fintype W] [Fintype I]
      (G : SimpleGraph W) [DecidableRel G.Adj] (c : W → Option I) (t m p a h z : ℕ),
      Profile G c d t m p a h z → Fintype.card W ≤ Z*z → C*h ≤ Fintype.card W →
      ∀ (N : ℕ) (f : Option I → ℕ), Counts c d t m p N f → Preserved G c d h N f

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

theorem partition_of_deletions (hd : 2 ≤ d) (hdel : DeletionTheorem d) :
    PartitionTheorem d := by
  choose C hc using hdel
  let B (Z : ℕ) := if hz : 0 < Z then C Z hz else 0
  obtain ⟨K,hk,he⟩ := extraction hd B
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hk)
  have hk₀ : 0 < (K:ℝ) := by exact_mod_cast hk
  refine ⟨1 / K,one_div_pos.mpr hk₀,(div_le_one hk₀).mpr hk',K,?_⟩
  intro n hn V _ hv H _ hh
  subst n
  obtain ⟨J,hJ,l,b,q,u,v,z,Z,pg,hq,hz,_,hs,hb,_⟩ := he V hn H hh
  have hscale : C Z hz * v ≤ Fintype.card V := by simpa [B,hz] using hb
  refine ⟨J,hJ,b,v,l,pg.last,pg.total,pg.room,?_⟩
  intro M f h₁ h₂ h₃
  have hf : ∑ i, f i ≤ q := by
    apply le_trans _ hq
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [div_mul_eq_mul_div,one_mul] at h₂
    exact_mod_cast (le_div_iff₀ hk₀).mp h₂
  obtain ⟨A,hA,h⟩ := hc Z hz V J H l b _ q u v z pg hs hscale M f ⟨h₁,hf,h₃⟩
  exact ⟨A,hA,fun D hD heq => h D hD fun i => (load_eq _ _ _).trans (heq i)⟩

theorem few_of_deletions (hd : 2 ≤ d) (hdel : DeletionTheorem d) : Few d :=
  few_of_partition (partition_of_deletions hd hdel)

end Papers.Paper01.KimLiu
