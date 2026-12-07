import KappaP.Skeleton
import KappaP.Items.A01
import KappaP.Items.A02
import KappaP.Items.A03
import KappaP.Items.A04
import KappaP.Items.A05
import KappaP.Items.A16
import KappaP.Items.A06
import KappaP.Items.A07
import KappaP.Items.A08
import KappaP.Items.A14
import KappaP.Items.A15
import KappaP.Items.A09
import KappaP.Items.A10
import KappaP.Items.A11
import KappaP.Items.A12
import KappaP.Items.A13
import KappaP.Items.D01
import KappaP.Items.D02
import KappaP.Items.D06
import KappaP.Items.D03
import KappaP.Items.D07
import KappaP.Items.D04
import KappaP.Items.D05
import KappaP.Items.M01
import KappaP.Items.M02
import KappaP.Items.K01
import KappaP.Items.K02
import KappaP.Items.K03
import KappaP.Items.K04
import KappaP.Items.K05
import KappaP.Items.K06
import KappaP.Items.K07
import KappaP.Items.K08
import KappaP.Items.K09
import KappaP.Items.K10
import KappaP.Items.K11
import KappaP.Items.K12
import KappaP.Items.K15
import KappaP.Items.K13
import KappaP.Items.K14
import KappaP.Items.N01
import KappaP.Items.N16
import KappaP.Items.N17
import KappaP.Items.N02
import KappaP.Items.N03
import KappaP.Items.N04
import KappaP.Items.N05
import KappaP.Items.N06
import KappaP.Items.N07
import KappaP.Items.N08
import KappaP.Items.N09
import KappaP.Items.N10
import KappaP.Items.N11
import KappaP.Items.N12
import KappaP.Items.N13
import KappaP.Items.N14
import KappaP.Items.N15
import KappaP.Items.C01
import KappaP.Items.C02
import KappaP.Items.C03
import KappaP.Items.C04
import KappaP.Items.C05
import KappaP.Items.C06
import KappaP.Items.C07
import KappaOmega2.Items.LKM
import B3High.Final
import B4Block.Final

/-!
# The main theorems

All items are proved. The public statements are in `SmallBases/OmegaTwo.lean`.
-/

set_option linter.style.longLine false

open scoped ArithmeticFunction.Omega

namespace KappaP

theorem inputs : Inputs where
  sieve := Omega3.R2.item_AbsCountR2
  kmid := KappaOmega2.itemLKM
  high := B3High.main
  four := B4Block.main.2.2.1
  nocarry := B4Block.main.2.2.2.2

theorem allItems : AllItems where
  A01 := itemA01
  A02 := itemA02
  A03 := itemA03
  A04 := itemA04
  A05 := itemA05
  A16 := itemA16
  A06 := itemA06
  A07 := itemA07
  A08 := itemA08
  A14 := itemA14
  A15 := itemA15
  A09 := itemA09
  A10 := itemA10
  A11 := itemA11
  A12 := itemA12
  A13 := itemA13
  D01 := itemD01
  D02 := itemD02
  D06 := itemD06
  D03 := itemD03
  D07 := itemD07
  D04 := itemD04
  D05 := itemD05
  M01 := itemM01
  M02 := itemM02
  K01 := itemK01
  K02 := itemK02
  K03 := itemK03
  K04 := itemK04
  K05 := itemK05
  K06 := itemK06
  K07 := itemK07
  K08 := itemK08
  K09 := itemK09
  K10 := itemK10
  K11 := itemK11
  K12 := itemK12
  K15 := itemK15
  K13 := itemK13
  K14 := itemK14
  N01 := itemN01
  N16 := itemN16
  N17 := itemN17
  N02 := itemN02
  N03 := itemN03
  N04 := itemN04
  N05 := itemN05
  N06 := itemN06
  N07 := itemN07
  N08 := itemN08
  N09 := itemN09
  N10 := itemN10
  N11 := itemN11
  N12 := itemN12
  N13 := itemN13
  N14 := itemN14
  N15 := itemN15
  C01 := itemC01
  C02 := itemC02
  C03 := itemC03
  C04 := itemC04
  C05 := itemC05
  C06 := itemC06
  C07 := itemC07

/-- **T1.** In every base `b ≥ 3` there are infinitely many integers whose first `⌊37L/100⌋` digits mirror their last
`⌊37L/100⌋` digits (`L` = number of digits), with at most two prime factors counted with multiplicity. -/
theorem infinite_kappaPal_Omega_le_two : MainTheoremK := (skeleton inputs allItems).1.1

/-- **T1, counting form.** -/
theorem many_kappaPal_Omega_le_two : MainCountK := (skeleton inputs allItems).1.2

/-- **T2.** In every base `b ≥ 3` there are infinitely many `n` with `Ω(n) ≤ 2` and a palindrome `m`, `|n - m| < n^(13/100)`. -/
theorem infinite_nearPal_Omega_le_two : MainNear := (skeleton inputs allItems).2.1

/-- **T2, counting form.** -/
theorem many_nearPal_Omega_le_two : MainNearCount := (skeleton inputs allItems).2.2

/-! ## The main theorems stated with Mathlib definitions only -/

/-- T1 (compare `kappa_palindromes_omega_le_two` of `KappaOmega2.FinalK`, with `7 * L / 20`). -/
theorem _root_.kappa_palindromes_37_50_omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (∀ i < 37 * (Nat.digits b n).length / 100,
        (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
      n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2}.Infinite :=
  infinite_kappaPal_Omega_le_two b hb

/-- T1, counting form (compare `kappa_palindromes_omega_le_two_count`). -/
theorem _root_.kappa_palindromes_37_50_omega_le_two_count : ∀ b : ℕ, 3 ≤ b → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (2 : ℝ) ^ (37 * (2 * N + 1) / 100) * ((b ^ (2 * N + 1 - 2 * (37 * (2 * N + 1) / 100)) : ℕ) : ℝ) /
        Real.log ((b : ℝ) ^ (2 * N + 1)) ≤
    (Finset.card (((Finset.Ico (b ^ (2 * N)) (b ^ (2 * N + 1))).filter
        (fun n => (∀ i < 37 * (Nat.digits b n).length / 100,
            (Nat.digits b n).getD i 0 = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0) ∧
          Nat.Coprime n (b ^ 3 - b))).filter
        (fun n => ArithmeticFunction.cardFactors n ≤ 2 ∧
          ∀ p ∈ n.primeFactors, ((b : ℝ) ^ (2 * N + 1)) ^ ((1 : ℝ) / 167) < (p : ℝ))) : ℝ) :=
  fun b hb => many_kappaPal_Omega_le_two b hb

/-- T2. -/
theorem _root_.near_palindromes_omega_le_two (b : ℕ) (hb : 3 ≤ b) :
    {n : ℕ | (n ≠ 0 ∧ ArithmeticFunction.cardFactors n ≤ 2) ∧
      ∃ m : ℕ, (Nat.digits b m).reverse = Nat.digits b m ∧ |(n : ℝ) - m| < (n : ℝ) ^ (13 / 100 : ℝ)}.Infinite :=
  infinite_nearPal_Omega_le_two b hb

end KappaP
