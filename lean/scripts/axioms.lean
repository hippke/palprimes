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
