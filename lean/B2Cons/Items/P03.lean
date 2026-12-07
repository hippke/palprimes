import B2Cons.Statements
import Palprimes.Major.Fejer

namespace B2Cons.P03

lemma psi_per (c : ℕ) (α : ℝ) : Palprimes.psiB 2 ((c : ℝ) * (α + 1)) = Palprimes.psiB 2 ((c : ℝ) * α) := by
  unfold Palprimes.psiB
  rw [show (c : ℝ) * (α + 1) = c * α + ((c : ℤ) : ℝ) by push_cast; ring, Palprimes.phiB_add_int]

end B2Cons.P03

theorem B2Cons.itemP03 : B2Cons.ItemP03 := by
  intro N K α
  unfold Palprimes.Fprod Palprimes.piK
  simp only [B2Cons.P03.psi_per, and_self]
