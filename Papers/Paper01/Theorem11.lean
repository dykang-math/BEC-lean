module

public import Papers.Paper01.LargeDegreeReduction
public import Papers.Paper01.References.KimLiu

@[expose] public section

namespace Papers.Paper01

/-- A single instance of the bounded-degree theorem suffices after fixing D₀. -/
theorem mainAt_of_largeDegreeBECAt_and_kimLiuAt {D₀ n₀ : ℕ}
    (hLarge : LargeDegreeBECAt D₀) (hKL : KimLiuAt D₀ n₀) : MainAt n₀ := by
  intro n hn V W _ _ hV hW H F _ _ hbec
  rcases le_or_gt (d H F) D₀ with hd | hd
  · exact hKL n hn V W hV hW H F hd hbec
  · exact hLarge n V W hV hW H F hd.le hbec

theorem theorem11_of_largeDegreeBEC_and_kimLiu
    (hLarge : LargeDegreeBEC) (hKL : KimLiu13) : Theorem11 := by
  obtain ⟨D₀, hD⟩ := hLarge
  obtain ⟨n₀, hn⟩ := hKL D₀
  refine ⟨max 1 n₀, Nat.zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro n h
  exact mainAt_of_largeDegreeBECAt_and_kimLiuAt hD hn n ((le_max_right _ _).trans h)

theorem theorem11_of_structural_results
    (h31 : Lemma31) (h32 : Proposition32) (h33 : Proposition33) (hKL : KimLiu13) :
    Theorem11 :=
  theorem11_of_largeDegreeBEC_and_kimLiu (largeDegreeBEC_of_structural_results h31 h32 h33) hKL

end Papers.Paper01
