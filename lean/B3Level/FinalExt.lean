import B3Level.Skeleton
import B3Level.Sieve.AbsCount
import B3Block.Final
import Omega3.Items.L09
import Omega3.Items.L11
import Omega3.Items.L12
import Omega3.Items.Q03
import Omega3.Items.S01
import Omega3.Items.S02
import Omega3.Items.S03
import Omega3.Items.S04
import Omega3.Items.S05
import Omega3.Items.S06
import Omega3.Items.S07
import Omega3.Items.S08
import Omega3.Items.S09
import Omega3.Items.S10
import Omega3.Items.S11
import Omega3.Items.S12
import Omega3.Items.S13
import Omega3.Items.S14
import Omega3.Items.S15
import Omega3.Items.M01
import Omega3.Items.M02
import Omega3.Items.M03
import Omega3.Items.M04
import Omega3.Items.M05
import Omega3.Items.M06
import Omega3.Items.M07
import Omega3.Items.M08
import Omega3.Items.M09
import Omega3.Items.M10
import Omega3.Items.M11
import Omega3.Items.M12
import Omega3.Items.M13

/-!
# The proved inputs from the other libraries

`ext : Ext` (Omega3 items L09, L11, L12, Q03 and the abstract sieve of item 0232) and `block8` (from `B3Block.main`).
No item of this library is used here.
-/

namespace B3Level

open Omega3 in
theorem absCountB : L0232.Item_AbsCountB :=
  L0232.item_AbsCountB_of_items itemS01 itemS02 itemS03 itemS04 itemS05 itemS06 itemS07 itemS08 itemS09 itemS10
    itemS11 itemS12 itemS13 itemS14 itemS15 itemM01 itemM02 itemM03 itemM04 itemM05 itemM06 itemM07 itemM08
    itemM09 itemM10 itemM11 itemM12 itemM13

theorem ext : Ext := ⟨Omega3.itemL09, Omega3.itemL11, Omega3.itemL12, Omega3.itemQ03, absCountB⟩

/-- The degree-8 block of `B3Block`. -/
theorem block8 : ∃ K : ℕ, 1 ≤ K ∧ BlockHyp 8 K (6739 / 10000) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 294 := ⟨_, rfl⟩
  have h1 : 1 ≤ 10 ^ e := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨200 * 10 ^ e, by omega, ?_⟩
  exact B3Block.main _ (Dvd.intro _ rfl) (by rw [← he]; omega)

end B3Level
