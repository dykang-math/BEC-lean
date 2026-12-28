module

public import Papers.Paper01.DegreeBounds

@[expose] public section

noncomputable section

namespace Papers.Paper01

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The degree plus one on the first side of the pair. -/
def D (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ := H.maxDegree + 1

/-- The same parameter on the second side. -/
abbrev A (F : SimpleGraph W) [DecidableRel F.Adj] : ℕ := D F

variable (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj]

def s : ℕ := min (D H) (A F)

theorem s_eq_d_add_one : s H F = d H F + 1 :=
  Nat.add_min_add_right _ _ _

theorem s_comm : s H F = s F H := min_comm _ _

theorem s_pos : 0 < s H F := by
  rw [s_eq_d_add_one]
  exact Nat.succ_pos _

/-- The two parameters in equation (2) use real exponents. -/
def psi (k : ℕ) : ℝ := Real.exp (-((Real.log (k : ℝ)) ^ ((2 : ℝ) / 5)))

/-- Epsilon in Sections 3–10, distinct from the free parameter in Corollary 1.3. -/
def structuralEpsilon (k : ℕ) : ℝ :=
  Real.exp (-((Real.log (k : ℝ)) ^ ((1 : ℝ) / 5)))

theorem psi_pos (k : ℕ) : 0 < psi k := Real.exp_pos _

theorem structuralEpsilon_pos (k : ℕ) : 0 < structuralEpsilon k := Real.exp_pos _

theorem psi_le_one {k : ℕ} (hk : 1 ≤ k) : psi k ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk)) _))

theorem structuralEpsilon_le_one {k : ℕ} (hk : 1 ≤ k) : structuralEpsilon k ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk)) _))

end Papers.Paper01
