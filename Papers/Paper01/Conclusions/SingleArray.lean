module

public import Papers.Paper01.ArrayPlacement
public import Papers.Paper01.Arrays.PairVacancies
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Conclusions

open scoped Classical
open Papers.Shared

open Arrays Blocks

variable {V : Type} [Fintype V] {a b : V} {e i j : V × V}

/-- A single full square, with a designated row as a witness of nonemptiness. -/
def single (a : V) : Layout V V Unit :=
  ⟨fun _ => (),Equiv.refl _,fun _ => ⟨a,rfl⟩⟩

theorem single_size (a : V) (j : Unit) : size (single a) j = Fintype.card V := by
  cases j
  simp [size,slots,single]

theorem single_mem (a : V) (e : V × V) : e ∈ entries (single a) :=
  (mem_entries _ _).mpr rfl

theorem single_square (a : V) (e : V × V) : e ∈ square (single a) () :=
  entry_square _ (single_mem a e)

theorem single_mass (a : V) (S : Finset (V × V)) :
    entryMass (single a) S = (S.card:ℝ) / Fintype.card V := by
  rw [mass_of_subset (single a) (j := ()) (fun i _ => single_square a i),single_size]

/-- Incompatibilities run between two designated rows, excluding the same column. -/
def oppositeRow (a b : V) (e : V × V) : Finset (V × V) :=
  Finset.univ.filter fun i => e.1 ≠ i.1 ∧
    ((e.2 = a ∧ i.2 = b) ∨ (e.2 = b ∧ i.2 = a))

theorem opposite_iff : i ∈ oppositeRow a b e ↔ e.1 ≠ i.1 ∧
    ((e.2 = a ∧ i.2 = b) ∨ (e.2 = b ∧ i.2 = a)) := by simp [oppositeRow]

def twoRows (h : a ≠ b) : Problem (single a) where
  forbidden := ∅
  on_board := Finset.empty_subset _
  I := oppositeRow a b
  valid _ i _ := single_mem a i
  symm hi := by
    rw [opposite_iff] at hi ⊢
    exact ⟨hi.1.symm,hi.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  separate hi := by
    obtain ⟨hp,⟨ha,hb⟩|⟨hb,ha⟩⟩ := opposite_iff.mp hi
    · exact ⟨hp,by rw [ha,hb]; exact h⟩
    exact ⟨hp,by rw [ha,hb]; exact h.symm⟩

theorem opposite_same_row (h : a ≠ b) (hi : i ∈ (twoRows h).I e)
    (hj : j ∈ (twoRows h).I e) : i.2 = j.2 := by
  rcases (opposite_iff.mp hi).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases (opposite_iff.mp hj).2 with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact h₂.trans h₄.symm
  · exact (h (h₁.symm.trans h₃)).elim
  · exact (h (h₃.symm.trans h₁)).elim
  · exact h₂.trans h₄.symm

theorem opposite_gain (h : a ≠ b) (e : V × V) : (twoRows h).gain e = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have he : (twoRows h).I e ∩ (twoRows h).I i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
    exact ((twoRows h).separate hj').2 (opposite_same_row h hi hj)
  simp [he,entryMass]

theorem opposite_count (h : a ≠ b) (e : V × V) :
    ((twoRows h).I e).card ≤ Fintype.card V-1 := by
  let U := Finset.univ.erase e.1
  have hc : U.card = Fintype.card V-1 := by simp [U]
  rw [← hc]
  apply Finset.card_le_card_of_injOn Prod.fst
  · exact fun i hi => Finset.mem_erase.mpr
      ⟨((twoRows h).separate hi).1.symm,Finset.mem_univ _⟩
  exact fun _ hi _ hj heq => Prod.ext heq (opposite_same_row h hi hj)

theorem opposite_exact (h : a ≠ b) (p : V) :
    ((twoRows h).I (p,a)).card = Fintype.card V-1 := by
  apply le_antisymm (opposite_count h _)
  have hc : (Finset.univ.erase p).card = Fintype.card V-1 := by simp
  rw [← hc]
  exact Finset.card_le_card_of_injOn (fun y => (y,b))
    (fun _ hy => opposite_iff.mpr ⟨(Finset.mem_erase.mp hy).1.symm,Or.inl ⟨rfl,rfl⟩⟩)
    (fun _ _ _ _ he => congrArg Prod.fst he)

theorem twoRows_impossible (h : a ≠ b) (s : ℝ) : ¬ Placement (twoRows h) ∅ s := by
  rintro ⟨M,hM,hl,_⟩
  have hm : matching (single a) M := fun l => (hl l).le
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (M ∩ row (single a) a).card
    from (hl (.inl a)).symm ▸ Nat.zero_lt_one)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (M ∩ row (single a) b).card
    from (hl (.inl b)).symm ▸ Nat.zero_lt_one)
  obtain ⟨hi,ha⟩ := Finset.mem_inter.mp hi
  obtain ⟨hj,hb⟩ := Finset.mem_inter.mp hj
  have hi' := ((mem_row _ _ _).mp ha).2
  have hj' := ((mem_row _ _ _).mp hb).2
  apply ((mem_available _ _ _).mp (hM hi)).2.2 j hj
  refine opposite_iff.mpr ⟨?_,Or.inl ⟨hi',hj'⟩⟩
  intro he
  have hij := hm.inj_fst (fun e _ => single_mem a e) hi hj he
  exact h (hi'.symm.trans ((congrArg Prod.snd hij).trans hj'))

/-- All of A1-A5 except the single-square mass bound, and no placement. -/
def MissingLocalBound (L : Layout V V Unit) (A : Problem L) (s ζ q : ℝ) : Prop :=
  GraphParameters s ζ ζ q ∧ A1 L ∅ 1 0 s q ∧ A2 L ∅ q ∧ A3 A ζ ζ ∧
    (∀ e, entryMass L (A.I e) ≤ 1-1/s) ∧ (∀ e, entryMass L (A.I e) ≤ 1+q/2) ∧
    (∀ e, A.gain e = 0) ∧ A5 A ζ ζ ∧
    ¬ A4 A q ∧ ¬ Placement A ∅ s

theorem single_mass_le_of_a4 {A : Problem (single a)} {q : ℝ} (h : A4 A q) (e : V × V) :
    entryMass (single a) (A.I e) ≤ q^100 := by
  have hw := (h e (single_mem a _)).2 ()
  rwa [Finset.inter_eq_left.mpr (fun i _ => single_square a i)] at hw

theorem twoRows_failure (h : a ≠ b) {ζ q : ℝ} (hp : GraphParameters (Fintype.card V) ζ ζ q)
    (hz : ζ ≤ 1) (hr : (q^100)⁻¹ ≤ (Fintype.card V:ℝ)) (hl : q^100 < 1/2) :
    MissingLocalBound (single a) (twoRows h) (Fintype.card V) ζ q := by
  have hn := Fintype.one_lt_card_iff.mpr ⟨a,b,h⟩
  have hv : (2:ℝ) ≤ Fintype.card V := Nat.ofNat_le_cast.mpr hn
  have hpos : (0:ℝ) < Fintype.card V := by linarith
  have hmass : (((Fintype.card V - 1 : ℕ):ℝ) / Fintype.card V) = 1-1/(Fintype.card V:ℝ) := by
    rw [Nat.cast_sub hn.le,Nat.cast_one,sub_div,div_self hpos.ne']
  have hζ := hp.1
  have hb (e : V × V) : entryMass (single a) ((twoRows h).I e) ≤ 1-1/(Fintype.card V:ℝ) := by
    rw [single_mass,← hmass]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (opposite_count h e)) hpos.le
  refine ⟨hp,⟨?_,?_⟩,?_,?_,hb,?_,opposite_gain h,?_,?_,twoRows_impossible h _⟩
  · intro j
    rw [single_size,pow_one]
    exact ⟨hr,le_rfl⟩
  · simp [occurrences]
  · exact fun _ he => (Finset.notMem_empty _ he).elim
  · have he : (twoRows h).forbidden = ∅ := rfl
    simp only [A3,he,Finset.empty_inter,entryMass,Finset.sum_empty]
    exact ⟨fun _ => by positivity,fun _ => by positivity⟩
  · intro e
    have hq : 0 < q := by rw [hp.2.2.2.2.1,min_self]; positivity
    exact (hb e).trans ((sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right
      (by positivity)))
  · intro j
    simp only [Problem.colMax,Problem.rowMax,opposite_gain,Finset.sup'_const,
      Finset.sum_const_zero,zero_div]
    constructor <;> linarith
  intro hlocal
  have hw := single_mass_le_of_a4 hlocal (a,a)
  rw [single_mass,opposite_exact,hmass] at hw
  linarith only [hw,hl,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hv]

open Filter

/-- The manuscript's logarithmic parameters work at every sufficiently large order. -/
theorem single_parameters :
    ∀ᶠ n : ℕ in atTop,
      let ζ := ((Real.log n)^2)⁻¹
      let q := ζ^5
      GraphParameters n ζ ζ q ∧ ζ ≤ 1 ∧ (q^100)⁻¹ ≤ (n:ℝ) ∧ q^100 < 1/2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10000).comp hlog
  filter_upwards [eventually_ge_atTop 1,hlog.eventually (eventually_ge_atTop 2),
    ht.eventually_le_const zero_lt_one] with n hn hl hu
  let L := Real.log (n:ℝ)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp : 1 ≤ L := by change (2:ℝ) ≤ L at hl; linarith
  have hp' := zero_lt_one.trans_le hp
  change L^10000 * Real.exp (-Real.log (n:ℝ)) ≤ 1 at hu
  rw [Real.exp_neg,Real.exp_log hn',← div_eq_mul_inv,div_le_iff₀ hn',one_mul] at hu
  have he : L^10 ≤ (n:ℝ)^((1:ℝ)/1000) := by
    have ht' := Real.rpow_le_rpow (pow_nonneg hp'.le 10000) hu
      (by norm_num : (0:ℝ) ≤ 1/1000)
    rw [← Real.rpow_natCast_mul hp'.le,
      show (↑(10000:ℕ):ℝ) * (1/1000) = (↑(10:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at ht'
    exact ht'
  have hζ : 0 < (L^2)⁻¹ := by positivity
  have hm : (L^2)⁻¹ = L^(-(2:ℝ)) := by rw [Real.rpow_neg hp'.le,Real.rpow_two]
  have hq : ((L^2)⁻¹)^5 = (L^10)⁻¹ := by rw [inv_pow,← pow_mul]
  have h₀ : 2 < L^1000 := by
    have h₂ : (2:ℝ) ≤ L := hl
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ hp (by decide : 2 ≤ 1000))
    nlinarith
  refine ⟨⟨hζ,hm.le,hζ,hm.le,by rw [min_self],?_⟩,?_,?_,?_⟩
  · rw [neg_div,Real.rpow_neg hn'.le,hq]
    exact inv_anti₀ (by positivity) he
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  · rw [hq,inv_pow,inv_inv,← pow_mul]
    exact (pow_le_pow_right₀ hp (by decide : 10 * 100 ≤ 10000)).trans hu
  rw [hq,inv_pow,← pow_mul,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h₀

theorem single_counterexample :
    ∀ᶠ n : ℕ in atTop,
      let ζ := ((Real.log n)^2)⁻¹
      ∃ (L : Layout (Fin n) (Fin n) Unit) (A : Problem L),
        A.forbidden = ∅ ∧ MissingLocalBound L A n ζ (ζ^5) := by
  filter_upwards [eventually_ge_atTop 2,single_parameters] with n hn h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,hn⟩
  have hne : a ≠ b := by intro he; have := congrArg Fin.val he; simp [a,b] at this
  refine ⟨single a,twoRows hne,rfl,?_⟩
  have hc := twoRows_failure hne (ζ := ((Real.log n)^2)⁻¹)
    (q := ((Real.log n)^2)⁻¹^5) (by rw [Fintype.card_fin]; exact h.1)
    h.2.1 (by rw [Fintype.card_fin]; exact h.2.2.1) h.2.2.2
  rwa [Fintype.card_fin] at hc

end Papers.Paper01.Conclusions
