module

public import Papers.Paper01.KimLiu.NearSpanningProof

@[expose] public section

noncomputable section

namespace Papers.Paper01

open scoped Classical
open Papers.Shared

/-- Kim and Liu, Theorem 1.3 in packing form. The order threshold
    is chosen separately for each bound on the smaller maximum degree. -/
theorem kimLiu13 : KimLiu13 :=
  KimLiu.kimLiu13_of_cases KimLiu.few KimLiu.many

end Papers.Paper01
