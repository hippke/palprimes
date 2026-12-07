import B3Level.Skeleton
import B3Level.FinalExt
import B3Level.Items.G01
import B3Level.Items.G02
import B3Level.Items.G03
import B3Level.Items.B01
import B3Level.Items.B02
import B3Level.Items.B03
import B3Level.Items.B04
import B3Level.Items.B05
import B3Level.Items.B06
import B3Level.Items.B07
import B3Level.Items.B08
import B3Level.Items.B09
import B3Level.Items.C01
import B3Level.Items.C02
import B3Level.Items.L01
import B3Level.Items.L02
import B3Level.Items.L03
import B3Level.Items.D01
import B3Level.Items.D02
import B3Level.Items.D03
import B3Level.Items.Q01
import B3Level.Items.Q02
import B3Level.Items.Q03
import B3Level.Items.Q04
import B3Level.Items.Q05
import B3Level.Items.O01
import B3Level.Items.O02

/-! # The final theorems, from all items -/

namespace B3Level

theorem allItems : AllItems :=
  ⟨itemG01, itemG02, itemG03, itemB01, itemB02, itemB03, itemB04, itemB05, itemB06, itemB07, itemB08, itemB09, itemC01, itemC02, itemL01, itemL02, itemL03, itemD01, itemD02, itemD03, itemQ01, itemQ02, itemQ03, itemQ04, itemQ05, itemO01, itemO02⟩

/-- **Theorem A.** A block with rate `ρ > 2θ` gives the level `θ`. -/
theorem main_level : LevelTheorem := levelTheorem allItems ext

/-- **Squares of primes.** -/
theorem main_squares : SquaresTheorem := squaresTheorem allItems ext

theorem main_levelSieve : LevelSieveTheorem := levelSieveTheorem allItems ext

theorem main_count : Omega3CountFromBlock := omega3Count allItems ext

/-- **Ω ≤ 3 from a block with rate above 0.68.** -/
theorem main_omega3 : Omega3FromBlock := omega3FromBlock allItems ext

/-- **Level and squares from the degree-8 block**, unconditional. -/
theorem main_level8 : Level8 := level8 allItems ext block8

theorem main_sieve8 : Sieve8Input := sieve8Input allItems main_level8

end B3Level
