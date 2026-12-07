import KappaP.Statements

namespace KappaP.C03
open Finset
end KappaP.C03

open Finset in
theorem KappaP.itemC03 : KappaP.ItemC03 := by
  unfold KappaP.ItemC03 KappaP.GoodG KappaOmega2.IsDigitWeight
  have hnn : ∀ n, 0 ≤ KappaP.g4 n := by
    intro n
    unfold KappaP.g4
    split_ifs <;> norm_num
  refine ⟨⟨hnn, ?_⟩, ?_, ?_, ?_⟩
  · unfold KappaP.g4
    norm_num [Finset.sum_range_succ]
  · unfold KappaP.g4
    norm_num
  · intro a
    unfold KappaP.g4
    split_ifs <;> norm_num
  · have hmw : KappaOmega2.mw4 4 KappaP.g4 = 939 / 5000 := by
      unfold KappaOmega2.mw4 KappaP.g4
      norm_num [Finset.sum_range_succ]
    rw [hmw]
    norm_num
