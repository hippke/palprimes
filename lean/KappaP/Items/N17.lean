import KappaP.Statements

-- further imports: none beyond KappaP.Statements (the statement uses Palprimes and KappaP names)

namespace KappaP.N17
open Finset

/-- The digits of a number below `b ^ f` sum back to it. -/
theorem digit_sum (b : ℕ) (hb : 2 ≤ b) (f : ℕ) : ∀ w : ℕ, w < b ^ f →
    ∑ i ∈ range f, (w / b ^ i % b) * b ^ i = w := by
  induction f with
  | zero =>
    intro w hw
    have h0 : w = 0 := by simp at hw; omega
    subst h0
    simp
  | succ f ih =>
    intro w hw
    have h1 : ∑ i ∈ range f, (w / b ^ (i + 1) % b) * b ^ (i + 1)
        = b * ∑ i ∈ range f, ((w / b) / b ^ i % b) * b ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    have hlt : w / b < b ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hw
    rw [Finset.sum_range_succ', h1, ih (w / b) hlt]
    simp only [pow_zero, Nat.div_one, mul_one]
    exact Nat.div_add_mod w b

/-- A sum of digits `x k < b` weighted by `b ^ k` is below `b ^ f`. -/
theorem sum_lt_pow (b f : ℕ) : ∀ x : ℕ → ℕ, (∀ k < f, x k < b) →
    ∑ k ∈ range f, x k * b ^ k < b ^ f := by
  induction f with
  | zero => intro x _; simp
  | succ f ih =>
    intro x hx
    rw [Finset.sum_range_succ, pow_succ]
    have ih' := ih x (fun k hk => hx k (by omega))
    have hxf := hx f (by omega)
    have hm : (x f + 1) * b ^ f ≤ b * b ^ f := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- The sum over `Icc 1 n` as a sum over `range n` shifted by one. -/
theorem sum_Icc_one (g : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, g k = ∑ j ∈ range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The coefficient of a shifted core digit: `c_{f+k} = b^f c_k` for the `k` of the core. -/
theorem cK_shift (b n f N k : ℕ) (hNn : N = n + f) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Palprimes.cK b N (f + k) = b ^ f * Palprimes.cK b n k := by
  unfold Palprimes.cK
  by_cases hkn' : k < n
  · rw [if_pos (show f + k < N by omega), if_pos hkn', mul_add, ← pow_add, ← pow_add,
      show 2 * N - (f + k) = f + (2 * n - k) by omega]
  · have hkn2 : k = n := by omega
    rw [hkn2, if_neg (show ¬ (f + n < N) by omega), if_neg (show ¬ (n < n) by omega), ← pow_add]
    congr 1
    omega

/-- The digit at position `k` of the palindrome: the outer `f` digits are those of `w`,
position `f` is `0`, and the positions `f + k` carry `d k`. -/
def digE (b f w : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < f then w / b ^ (f - 1 - k) % b else if k = f then 0 else d (k - f) % b

theorem digE_lt {b : ℕ} (hb : 0 < b) (f w : ℕ) (d : ℕ → ℕ) (k : ℕ) : digE b f w d k < b := by
  unfold digE
  split_ifs
  · exact Nat.mod_lt _ hb
  · exact hb
  · exact Nat.mod_lt _ hb

/-- The digit vector of the palindrome. -/
def digV (b N f w : ℕ) (d : ℕ → ℕ) (hb : 0 < b) : Palprimes.DigVec b N :=
  fun k => ⟨digE b f w d k, digE_lt hb f w d k⟩

theorem palVal_eq (b N f w : ℕ) (d : ℕ → ℕ) (hb : 0 < b) :
    Palprimes.palVal b N (digV b N f w d hb) =
      ∑ k ∈ range (N + 1), digE b f w d k * Palprimes.cK b N k := by
  unfold Palprimes.palVal
  exact Fin.sum_univ_eq_sum_range (fun k => digE b f w d k * Palprimes.cK b N k) (N + 1)

/-- The core statement, with `N = n + f`. -/
theorem core (b n f N w : ℕ) (d : ℕ → ℕ) (hb : 3 ≤ b) (hNn : N = n + f) (hf : 1 ≤ f)
    (hw1 : b ^ (f - 1) ≤ w) (hw2 : w < 2 * b ^ (f - 1))
    (hd : ∀ k ∈ Icc 1 n, d k < b) :
    ∃ v : ℕ, v < b ^ f ∧
      (Nat.digits b (v + b ^ f * (∑ k ∈ Icc 1 n, d k * Palprimes.cK b n k) +
          w * b ^ (2 * N + 1 - f))).reverse =
        Nat.digits b (v + b ^ f * (∑ k ∈ Icc 1 n, d k * Palprimes.cK b n k) +
          w * b ^ (2 * N + 1 - f)) := by
  have hb0 : 0 < b := by omega
  have hbf : b ^ f = b * b ^ (f - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hwf : w < b ^ f := by
    rw [hbf]
    have := Nat.mul_le_mul_right (b ^ (f - 1)) (show 2 ≤ b by omega)
    linarith
  -- the outer digit is `1`
  have hD0 : digE b f w d 0 ≠ 0 := by
    unfold digE
    rw [if_pos (show 0 < f by omega)]
    have hq : w / b ^ (f - 1 - 0) = 1 := by
      rw [Nat.sub_zero]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hq, Nat.mod_eq_of_lt (show 1 < b by omega)]
    exact one_ne_zero
  have hD0' : ((digV b N f w d hb0 0 : Fin b) : ℕ) ≠ 0 := by
    show digE b f w d ((0 : Fin (N + 1)) : ℕ) ≠ 0
    rw [Fin.val_zero]
    exact hD0
  -- the value of the outer part
  have hvlt : ∑ k ∈ range f, digE b f w d k * b ^ k < b ^ f :=
    sum_lt_pow b f (digE b f w d) (fun k _ => digE_lt hb0 f w d k)
  -- splitting the sum over positions
  have hA : ∑ k ∈ range (N + 1), digE b f w d k * Palprimes.cK b N k
      = ∑ k ∈ range f, digE b f w d k * Palprimes.cK b N k
        + ∑ k ∈ Ico f (N + 1), digE b f w d k * Palprimes.cK b N k :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hB : ∑ k ∈ range f, digE b f w d k * Palprimes.cK b N k
      = (∑ k ∈ range f, digE b f w d k * b ^ k)
        + ∑ k ∈ range f, digE b f w d k * b ^ (2 * N - k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    unfold Palprimes.cK
    rw [if_pos (show k < N by omega)]
    ring
  have hC : ∑ k ∈ Ico f (N + 1), digE b f w d k * Palprimes.cK b N k
      = b ^ f * ∑ k ∈ Icc 1 n, d k * Palprimes.cK b n k := by
    rw [Finset.sum_Ico_eq_sum_range, show N + 1 - f = n + 1 by omega, Finset.sum_range_succ']
    have h0 : digE b f w d (f + 0) = 0 := by
      unfold digE
      simp
    have hS : ∑ k ∈ Icc 1 n, d k * Palprimes.cK b n k
        = ∑ j ∈ range n, d (j + 1) * Palprimes.cK b n (j + 1) :=
      sum_Icc_one _ n
    rw [h0, zero_mul, add_zero, hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hF : digE b f w d (f + (j + 1)) = d (j + 1) := by
      unfold digE
      rw [if_neg (show ¬ (f + (j + 1) < f) by omega), if_neg (show ¬ (f + (j + 1) = f) by omega),
        Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt (hd (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]
    rw [hF, cK_shift b n f N (j + 1) hNn (by omega) (by omega)]
    ring
  -- the mirrored outer digits
  have hD : ∑ k ∈ range f, digE b f w d k * b ^ (2 * N - k) = b ^ (2 * N + 1 - f) * w := by
    have h1 : ∑ k ∈ range f, digE b f w d k * b ^ (2 * N - k)
        = ∑ j ∈ range f, (w / b ^ (f - 1 - j) % b) * (b ^ (2 * N + 1 - f) * b ^ (f - 1 - j)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hk' : digE b f w d k = w / b ^ (f - 1 - k) % b := by
        unfold digE
        rw [if_pos hk]
      have hp : b ^ (2 * N - k) = b ^ (2 * N + 1 - f) * b ^ (f - 1 - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hk', hp]
    have hrefl : ∑ j ∈ range f, (w / b ^ (f - 1 - j) % b) * (b ^ (2 * N + 1 - f) * b ^ (f - 1 - j))
        = ∑ j ∈ range f, (w / b ^ j % b) * (b ^ (2 * N + 1 - f) * b ^ j) :=
      Finset.sum_range_reflect (fun i => (w / b ^ i % b) * (b ^ (2 * N + 1 - f) * b ^ i)) f
    rw [h1, hrefl]
    have hds := digit_sum b (by omega) f w hwf
    calc ∑ j ∈ range f, (w / b ^ j % b) * (b ^ (2 * N + 1 - f) * b ^ j)
        = b ^ (2 * N + 1 - f) * ∑ j ∈ range f, (w / b ^ j % b) * b ^ j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = b ^ (2 * N + 1 - f) * w := by rw [hds]
  have hPal : (∑ k ∈ range f, digE b f w d k * b ^ k)
      + b ^ f * (∑ k ∈ Icc 1 n, d k * Palprimes.cK b n k) + w * b ^ (2 * N + 1 - f)
        = Palprimes.palVal b N (digV b N f w d hb0) := by
    rw [palVal_eq, hA, hB, hC, hD]
    ring
  refine ⟨∑ k ∈ range f, digE b f w d k * b ^ k, hvlt, ?_⟩
  rw [hPal, Palprimes.digits_palVal b N (by omega) (digV b N f w d hb0) hD0',
    Palprimes.palList_reverse]

end KappaP.N17

open Finset in
theorem KappaP.itemN17 : KappaP.ItemN17 := by
  intro b N w d hb hN hw1 hw2 hd
  have hfN : KappaP.fN N ≤ N := by unfold KappaP.fN; omega
  have hf1 : 1 ≤ KappaP.fN N := by unfold KappaP.fN; omega
  have hNn : N = KappaP.nN N + KappaP.fN N := by unfold KappaP.nN; omega
  unfold KappaP.VN at hw1 hw2
  exact KappaP.N17.core b (KappaP.nN N) (KappaP.fN N) N w d hb hNn hf1 hw1 hw2 hd
