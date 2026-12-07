import KappaP.Statements
import KappaOmega2.Items.LK07
import KappaOmega2.Items.L03
import KappaOmega2.Items.L07_Fej
import KappaOmega2.FejerPsi4

namespace KappaP.C07

open Finset KappaOmega2

/-- Strict fourth moment: `m_w(4) < 1/b` for `b ≥ 3` (copy of `KappaOmega2.LK07_mw4` with `<`). -/
lemma C07_mw4_lt (hF : FejerM4Stmt) (b : ℕ) (hb : 3 ≤ b) : mw4 b (recGKR b) < 1 / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [lt_div_iff₀ hbR]
  by_cases hodd : b % 2 = 1
  · have h6 : b ≠ 6 := by omega
    have h8 : b ≠ 8 := by omega
    have hm : 1 ≤ mB b := by unfold mB; omega
    have hfun : recGKR b = recGR b := by
      funext a
      simp [recGKR, recGR, recGK, recG, hodd, h6, h8, mB]
    rw [hfun, L07_mw4_fej hF b h6 h8 hm]
    have hM2 : (2 : ℚ) ≤ ((mB b : ℕ) : ℚ) := by
      have : 2 ≤ mB b := by unfold mB; omega
      exact_mod_cast this
    have key := KappaOmega2.psi4_odd ((mB b : ℕ) : ℚ) hM2
    have hbq : (b : ℚ) = 2 * ((mB b : ℕ) : ℚ) - 1 := by
      have : b + 1 = 2 * mB b := by unfold mB; omega
      have : (b : ℚ) + 1 = 2 * ((mB b : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    rw [← hbq] at key
    rw [show (b : ℝ) = ((b : ℚ) : ℝ) by norm_cast, ← Rat.cast_mul, show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num,
      Rat.cast_lt]
    linarith
  · set m := b / 2 with hmdef
    have hm : 1 ≤ m := by omega
    have hb2 : b = 2 * m := by omega
    have hfun : recGKR b = fun a => ((prodW m a : ℚ) : ℝ) := by
      funext a
      simp [recGKR, recGK, hodd, hmdef]
    rw [hfun, hb2, LK07_mw4_prod m hm]
    have hM2 : (2 : ℚ) ≤ (m : ℚ) := by
      have : 2 ≤ m := by omega
      exact_mod_cast this
    have key := KappaOmega2.psi4_even (m : ℚ) hM2
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have heq : ((m : ℚ) * (m + 1) * (2 * m + 1) * (151 * (m : ℚ) ^ 4 + 302 * (m : ℚ) ^ 3 + 161 * (m : ℚ) ^ 2 +
        10 * m + 6) / 630) / ((m : ℚ) * (m + 1)) ^ 4 =
        (2 * (m : ℚ) + 1) * (151 * (m : ℚ) ^ 4 + 302 * (m : ℚ) ^ 3 + 161 * (m : ℚ) ^ 2 + 10 * m + 6) /
          (630 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3) := by
      field_simp
    rw [heq]
    rw [show ((2 * m : ℕ) : ℝ) = (((2 * m : ℕ) : ℚ) : ℝ) by norm_cast, ← Rat.cast_mul,
      show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt]
    push_cast
    linarith

end KappaP.C07

open Finset in
theorem KappaP.itemC07 : KappaP.ItemC07 := by
  unfold KappaP.ItemC07 KappaP.GoodG
  intro b hb
  have hb3 : 3 ≤ b := by omega
  obtain ⟨h1, h2, h3, -⟩ := KappaOmega2.itemLK07 KappaOmega2.itemL03 b hb3
  exact ⟨h1, h2, h3, KappaP.C07.C07_mw4_lt KappaOmega2.itemL03 b hb3⟩
