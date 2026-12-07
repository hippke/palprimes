import B2Cons.SkelAP
import B2Cons.SkelW

/-! # The skeleton: all targets from the items -/

namespace B2Cons

/-- Everything. -/
structure Targets : Prop where
  squares : SquaresB2
  divisors : DivisorsB2
  dichCount : DichotomyCountB2
  dich : DichotomyB2
  dich2Count : Dichotomy2CountB2
  dich2 : Dichotomy2B2
  omega4Count : Omega4CountB2
  omega4 : Omega4LargeFactorsB2
  almostCount : AlmostPalCountB2
  almost : AlmostPalB2
  near : NearPalB2

theorem skeleton (A : AllItems) : Targets where
  squares := squaresB2 A
  divisors := divisorsB2 (squaresB2 A)
  dichCount := dichotomyCountB2 (squaresB2 A)
  dich := dichotomyB2 (squaresB2 A)
  dich2Count := dichotomy2CountB2 A (squaresB2 A)
  dich2 := dichotomy2B2 A (squaresB2 A)
  omega4Count := omega4CountB2 A (squaresB2 A)
  omega4 := omega4LargeFactorsB2 A (squaresB2 A)
  almostCount := almostPalCountB2 A
  almost := almostPalB2 A
  near := nearPalB2 A

end B2Cons
