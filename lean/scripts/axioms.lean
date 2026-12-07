import Palprimes
import SmallBases.Final
/-! Run with `lake env lean scripts/axioms.lean`. Expected output: only `propext`,
`Classical.choice`, `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`). -/
#print axioms Palprimes.infinite_palindromes_Omega_le_five
#print axioms Palprimes.almostPalprimesInfinite_five
#print axioms Palprimes.many_palindromes_Omega_le_five
#print axioms Palprimes.infinite_palindromes_Omega_le_five_large_factors
#print axioms Palprimes.MT.infinite_palindromes_Omega_le_four
#print axioms Palprimes.MT.almostPalprimesInfinite_four
#print axioms Palprimes.MT.level_piStar_theta
#print axioms Palprimes.MT.many_palindromes_Omega_le_four
#print axioms Palprimes.MT.infinite_palindromes_Omega_le_four_large_factors
-- Ω ≤ 3 in every base b ≥ 5, in base 3, in base 4, and in every base b ≥ 3
#print axioms Omega3.infinite_palindromes_Omega_le_three
#print axioms Omega3.many_palindromes_Omega_le_three
#print axioms Omega3.infinite_palindromes_Omega_le_three_large_factors
#print axioms SmallBases.infinite_palindromes_Omega_le_three
#print axioms SmallBases.many_palindromes_Omega_le_three
#print axioms SmallBases.infinite_palindromes_Omega_le_three_large_factors
#print axioms SmallBases.infinite_palindromes_Omega_le_three_base3
#print axioms SmallBases.many_palindromes_Omega_le_three_base3
#print axioms SmallBases.infinite_palindromes_Omega_le_three_large_factors_base3
#print axioms SmallBases.infinite_palindromes_Omega_le_three_base4
#print axioms SmallBases.many_palindromes_Omega_le_three_base4
#print axioms SmallBases.infinite_palindromes_Omega_le_three_large_factors_base4
-- side results on the digit-weighted palindromes, and the blocks
#print axioms SmallBases.level_of_block_base3
#print axioms SmallBases.level_base3
#print axioms SmallBases.squares_base3
#print axioms SmallBases.level_base4
#print axioms SmallBases.squares_base4
#print axioms SmallBases.block_base3_degree8
#print axioms SmallBases.block_base3_degree14
#print axioms SmallBases.block_base4
#print axioms SmallBases.block_base4_exponent
#print axioms SmallBases.noCarry_base4
#print axioms SmallBases.palSet_eq_piStar_base3
#print axioms SmallBases.palSet_eq_piStar_base4
-- base 2: level of distribution 0.314, the dichotomy, Ω ≤ 4 with large factors, almost-palindromes
#print axioms SmallBases.level_base2
#print axioms SmallBases.level_elementary_base2
#print axioms SmallBases.squares_base2
#print axioms SmallBases.many_palindromes_divisors_base2
#print axioms SmallBases.infinite_palindromes_dichotomy_base2
#print axioms SmallBases.many_palindromes_dichotomy_base2
#print axioms SmallBases.infinite_palindromes_dichotomy_large_factors_base2
#print axioms SmallBases.many_palindromes_dichotomy_large_factors_base2
#print axioms SmallBases.infinite_palindromes_Omega_le_four_large_factors_base2
#print axioms SmallBases.many_palindromes_Omega_le_four_large_factors_base2
#print axioms SmallBases.infinite_almost_palindromes_Omega_le_three_base2
#print axioms SmallBases.infinite_almost_palindromes_Omega_le_three_digits_base2
#print axioms SmallBases.many_almost_palindromes_Omega_le_three_base2
#print axioms SmallBases.near_palindromes_Omega_le_three_base2
#print axioms SmallBases.palSet_eq_piStar_base2
-- Ω ≤ 2 in every base b ≥ 3: κ-palindromes with κ = 37/50, near palindromes
#print axioms KappaP.infinite_kappaPal_Omega_le_two
#print axioms KappaP.many_kappaPal_Omega_le_two
#print axioms KappaP.infinite_nearPal_Omega_le_two
#print axioms KappaP.many_nearPal_Omega_le_two
#print axioms kappa_palindromes_37_50_omega_le_two
#print axioms kappa_palindromes_37_50_omega_le_two_count
#print axioms near_palindromes_omega_le_two
#print axioms SmallBases.infinite_kappa_palindromes_Omega_le_two
#print axioms SmallBases.many_kappa_palindromes_Omega_le_two
#print axioms SmallBases.infinite_near_palindromes_Omega_le_two
#print axioms SmallBases.many_near_palindromes_Omega_le_two
