import B4Level.Skeleton
import B4Level.FinalExt
import B4Level.Bridge
import B4Block.Final
import B4Level.Items.G01
import B4Level.Items.G03
import B4Level.Items.R01
import B4Level.Items.B04
import B4Level.Items.B05
import B4Level.Items.B06
import B4Level.Items.B07
import B4Level.Items.B09
import B4Level.Items.C01
import B4Level.Items.C02
import B4Level.Items.L01
import B4Level.Items.L02
import B4Level.Items.L03
import B4Level.Items.D03
import B4Level.Items.Q01
import B4Level.Items.Q02
import B4Level.Items.Q03
import B4Level.Items.Q04
import B4Level.Items.Q05
import B4Level.Items.O01
import B4Level.Items.O02

/-! # The final theorems, from all items and `B4Block.Final` -/

namespace B4Level

theorem allItems : AllItems :=
  ⟨itemG01, itemG03, itemR01, itemB04, itemB05, itemB06, itemB07, itemB09, itemC01, itemC02, itemL01, itemL02, itemL03, itemD03, itemQ01, itemQ02, itemQ03, itemQ04, itemQ05, itemO01, itemO02⟩

/-- Everything from the statements of `B4Block`, before its proof is used. -/
theorem main_cond (hB : B4Block.MainB4p) (hR : B4Block.NoCarryB4) :
    LevelB4 ∧ SquaresB4 ∧ LevelSieveB4 ∧ CountB4 ∧ Omega3B4 :=
  (skeleton allItems ext).2.2 (blockStmt_of hB hR)

theorem main_levelTheorem : LevelTheorem := levelTheorem allItems ext

theorem main_squaresTheorem : SquaresTheorem := squaresTheorem allItems ext

theorem main_all : LevelB4 ∧ SquaresB4 ∧ LevelSieveB4 ∧ CountB4 ∧ Omega3B4 :=
  main_cond B4Block.main.2.2.1 B4Block.main.2.2.2.2

/-- **The level of distribution**, unconditional. -/
theorem main_level : LevelB4 := main_all.1

/-- **Squares of primes**, unconditional. -/
theorem main_squares : SquaresB4 := main_all.2.1

theorem main_levelSieve : LevelSieveB4 := main_all.2.2.1

theorem main_count : CountB4 := main_all.2.2.2.1

/-- **Infinitely many base-4 palindromes have at most three prime factors.** Mathlib notions only, no hypothesis. -/
theorem omega3_base4 :
    {n : ℕ | (Nat.digits 4 n).reverse = Nat.digits 4 n ∧ Nat.IsAtMostAlmostPrime 3 n}.Infinite := main_all.2.2.2.2

end B4Level
