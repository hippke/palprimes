import B4Level.Statements
import Palprimes.ExpSum.Collision

namespace B4Level.B05
open B4Level B3Block Finset

/-- `(e(t)).re = cos (2πt)`. -/
lemma re_ee (t : ℝ) : (Palprimes.ee t).re = Real.cos (2 * Real.pi * t) := by
  unfold Palprimes.ee
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

end B4Level.B05

theorem B4Level.itemB05 : B4Level.ItemB05 := by
  intro q w β hq
  have hq' : 0 < q := by omega
  have hsum : ∑ h ∈ Finset.range q, Real.cos (2 * Real.pi * (w : ℝ) * ((h : ℝ) / q + β))
      = (∑ h ∈ Finset.range q, Palprimes.ee ((w : ℝ) * h / q) * Palprimes.ee ((w : ℝ) * β)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Palprimes.ee_add, B4Level.B05.re_ee]
    congr 1
    ring
  have hwb : (Palprimes.ee ((w : ℝ) * β)).re = Real.cos (2 * Real.pi * (w : ℝ) * β) := by
    rw [B4Level.B05.re_ee]
    ring_nf
  rw [hsum, ← Finset.sum_mul, Palprimes.sum_ee_root q hq' w]
  split_ifs with hd
  · simp [Complex.mul_re, hwb]
  · simp
