import B3Level.Sieve.S0232
import Omega3.SkelMain
import Palprimes.Omega4.Skeleton

/-!
# Item 0232, Stage 1: the abstract count from the Omega3 sieve in every base `b ≥ 2`

`item_AbsCountB_of_items`: item 0194's `item_AbsCount_of_items` (the argument of `Omega3.count_lower` with the
palindrome weights replaced by an abstract weight `a ≥ 0` on a finite set `S`, the level and square sums kept
explicit) with `b` in place of 2: sets coprime to `b³ − b`, density `rhoB b`, the Omega3 items applied at `b`.
`item_AbsCountSetB_of`: the counting form for sets (`a = 1`).
-/

set_option linter.style.longLine false

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace L0232

open Omega3 Palprimes Palprimes.Greaves L0194

theorem rhoB_of_not_coprime (b d : ℕ) (hd : ¬ Nat.Coprime d (bigB b)) : rhoB b d = 0 := by
  unfold rhoB
  rw [ite_eq_right hd]

theorem Ad_of_not_coprimeB (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (hS : ∀ n ∈ S, Nat.Coprime n (bigB b)) (d : ℕ)
    (hd : ¬ Nat.Coprime d (bigB b)) : Ad S a d = 0 := by
  unfold Ad
  apply Finset.sum_eq_zero
  intro n hn
  rw [ite_eq_right]
  intro hdn
  exact hd (Nat.Coprime.coprime_dvd_left hdn (hS n hn))

theorem RdB_of_not_coprime (b : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (hS : ∀ n ∈ S, Nat.Coprime n (bigB b))
    (d : ℕ) (hd : ¬ Nat.Coprime d (bigB b)) : RdB b S a X d = 0 := by
  unfold RdB
  rw [Ad_of_not_coprimeB b S a hS d hd, rhoB_of_not_coprime b d hd]
  ring

set_option maxHeartbeats 4000000 in
/-- **Stage 1, conditional form.** The abstract count in every base `b ≥ 2` from the sequence-free items of Omega3. -/
theorem item_AbsCountB_of_items : Item_AbsCountB_of_items := by
  intro hS01 hS02 hS03 hS04 hS05 hS06 hS07 hS08 hS09 hS10 hS11 hS12 hS13 hS14 hS15
    hM01 hM02 hM03 hM04 hM05 hM06 hM07 hM08 hM09 hM10 hM11 hM12 hM13 b hb
  classical
  -- the band data
  obtain ⟨B, ε₀, hε₀, hB, hallow, hcEta, hcost⟩ := hS10
  obtain ⟨ε, hε, hε1, cM, hcM, yM, hMT⟩ :=
    mainterm_lower hS05 hS13 hS14 hM01 hM02 hM03 hM04 hM05 hM06 hM07 hM08 hM09 hM10 hM11 hM12 hM13 b hb B hB
      hcEta hcost
  obtain ⟨yP, hP⟩ := pointwise hS01 hS02 hS03 hS04 hS05 hS06 hS07 hS08 hS09 hS12 hS13 hS14 hS15 b hb B hB ε₀ hε₀
    hallow ε hε hε1
  have hetas : ∀ e ∈ ([] :: B.etas), StepOK e := by
    intro e he
    rcases List.mem_cons.1 he with h | h
    · rw [h]; exact stepOK_nil
    · exact hB.2.2.2.2.1 e h
  obtain ⟨K, yK, hK⟩ := hS11 b hb B hB (hS09 b hb _ hetas) ε hε.le hε1
  set Kp : ℝ := max K 0 with hKp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hW1 : (0 : ℝ) < W1 := by norm_num [W1]
  refine ⟨cM / W1, div_pos hcM hW1, Kp / W1, div_nonneg hKp0 hW1.le, max (max yM yP) (max yK 2), ?_⟩
  intro y hy S a X hS ha hX
  have hyM : yM ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyP : yP ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyK : yK ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy2 : 2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy1 : 1 < y := by linarith
  have hSB : ∀ n ∈ S, Nat.Coprime n (bigB b) := fun n hn => (hS n hn).2.2
  obtain ⟨hw0, hwle, hwU, hwzero, hwlin, -, -⟩ := hS05 y hy1
  -- notation
  set c := cSieve b B ε y with hcdef
  set DP := (primorialLt (y ^ UU)).divisors with hDP
  set w := wy y with hw
  set tgt : ℕ → ℝ := ptarget y UU w with htgt
  -- (P) lower bound of the sieve sum
  have hpt : ∀ n ∈ S, a n * (∑ d ∈ n.divisors, c d) ≤ a n * tgt n := by
    intro n hn
    obtain ⟨hn2, hnx, -⟩ := hS n hn
    exact mul_le_mul_of_nonneg_left (hP y hyP n hn2 hnx) (ha n)
  have hsupp : ∀ d, c d ≠ 0 → d ∈ DP ∧ Squarefree d ∧ 1 ≤ d ∧ (d : ℝ) ≤ y := by
    intro d hd
    obtain ⟨⟨hsq, h1, hy', hdvd⟩, -⟩ := hK y hyK d hd
    refine ⟨?_, hsq, h1, hy'⟩
    rw [hDP, Nat.mem_divisors]
    refine ⟨hdvd, ?_⟩
    unfold primorialLt; exact Finset.prod_ne_zero_iff.2 (fun p hp => ((mem_primesBelow _ p).1 hp).1.ne_zero)
  have hdiv_eq : ∀ n ∈ S, a n * (∑ d ∈ n.divisors, c d) =
      a n * ∑ d ∈ DP, (if d ∣ n then c d else 0) := by
    intro n hn
    have h0 : n ≠ 0 := by have := (hS n hn).1; omega
    congr 1
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Nat.mem_divisors.2 ⟨hd.2, h0⟩
    · intro d hd
      rw [Finset.mem_sdiff, Finset.mem_filter] at hd
      by_contra hcd
      exact hd.2 ⟨(hsupp d hcd).1, (Nat.mem_divisors.1 hd.1).1⟩
    · intro d _; rfl
  have hexch : ∑ n ∈ S, a n * (∑ d ∈ n.divisors, c d) = ∑ d ∈ DP, c d * Ad S a d := by
    rw [Finset.sum_congr rfl hdiv_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    unfold Ad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have hsplit : ∑ d ∈ DP, c d * Ad S a d = X * MTs b B ε y + ∑ d ∈ DP, c d * RdB b S a X d := by
    unfold MTs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    unfold RdB; ring
  have hrem : -(Kp * levelSumB b S a X ⌊y⌋₊) ≤ ∑ d ∈ DP, c d * RdB b S a X d := by
    have h1 : |∑ d ∈ DP, c d * RdB b S a X d| ≤
        ∑ d ∈ DP.filter (fun d => c d ≠ 0 ∧ Nat.Coprime d (bigB b)), Kp * ((3 : ℝ) ^ ω d * |RdB b S a X d|) := by
      rw [Finset.sum_filter]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d _ => ?_))
      split_ifs with hcd
      · rw [abs_mul]
        have := (hK y hyK d hcd.1).2
        have hK' : |c d| ≤ Kp * 3 ^ ω d := le_trans this (by gcongr; exact le_max_left _ _)
        calc |c d| * |RdB b S a X d| ≤ Kp * 3 ^ ω d * |RdB b S a X d| := by gcongr
          _ = _ := by ring
      · rw [not_and_or] at hcd
        rcases hcd with hcd | hcd
        · push Not at hcd; rw [hcd]; simp
        · rw [RdB_of_not_coprime b S a X hSB d hcd]; simp
    have h2 : ∑ d ∈ DP.filter (fun d => c d ≠ 0 ∧ Nat.Coprime d (bigB b)), Kp * ((3 : ℝ) ^ ω d * |RdB b S a X d|) ≤
        Kp * levelSumB b S a X ⌊y⌋₊ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hKp0
      unfold levelSumB
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rw [Finset.mem_filter] at hd
        obtain ⟨-, hsq, h1, hy'⟩ := hsupp d hd.2.1
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h1, Nat.le_floor hy'⟩, hsq, hd.2.2⟩
      · intro d _ _; positivity
    have := neg_abs_le (∑ d ∈ DP, c d * RdB b S a X d)
    linarith
  -- (U) upper bound of the sieve sum
  have hwminFac : ∀ n : ℕ, 2 ≤ n → 0 < w n.minFac → y ^ mm < (n.minFac : ℝ) := by
    intro n hn hpos
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    by_contra hle
    push Not at hle
    have := hwzero _ hp hle
    rw [hw] at hpos
    linarith
  have hup : ∀ n ∈ S, a n * tgt n ≤
      W1 * ((if IsGood y n then a n else 0) + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) := by
    intro n hn
    have ha0 := ha n
    have hsum0 : 0 ≤ ∑ p ∈ Pset y, (if p ^ 2 ∣ n then a n else 0) :=
      Finset.sum_nonneg (fun p _ => by split_ifs <;> first | exact ha0 | exact le_rfl)
    have hg0 : 0 ≤ (if IsGood y n then a n else 0) := by split_ifs <;> first | exact ha0 | exact le_rfl
    have hrhs0 : 0 ≤ W1 * ((if IsGood y n then a n else 0) + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) :=
      mul_nonneg hW1.le (add_nonneg hg0 hsum0)
    obtain ⟨hn2, -, -⟩ := hS n hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have htgt_le : tgt n ≤ W1 := by
      rw [htgt]; unfold ptarget; split_ifs
      · exact hwle _ hp
      · norm_num [W1]
    by_cases hnu : nu n (y ^ UU) ≤ 3
    · have htn : tgt n = w n.minFac := by rw [htgt]; unfold ptarget; rw [ite_eq_left hnu]
      by_cases hwpos : 0 < w n.minFac
      · have hbig := hwminFac n hn2 hwpos
        by_cases hbad : ∃ p ∈ Pset y, p ^ 2 ∣ n
        · obtain ⟨p, hpP, hpn⟩ := hbad
          have hsingle : a n ≤ ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0 := by
            have := Finset.single_le_sum (f := fun p => if p ^ 2 ∣ n then a n else 0)
              (fun q _ => by split_ifs <;> first | exact ha0 | exact le_rfl) hpP
            simpa [hpn] using this
          calc a n * tgt n ≤ a n * W1 := mul_le_mul_of_nonneg_left htgt_le ha0
            _ ≤ W1 * ((if IsGood y n then a n else 0) + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) := by
                nlinarith
        · push Not at hbad
          have hallbig : ∀ p ∈ n.primeFactors, y ^ mm < (p : ℝ) := by
            intro p hp'
            have : n.minFac ≤ p := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp').two_le
              (Nat.dvd_of_mem_primeFactors hp')
            have : (n.minFac : ℝ) ≤ p := by exact_mod_cast this
            linarith
          have hsq : ∀ p : ℕ, p.Prime → y ^ mm < p → (p : ℝ) < y ^ UU → ¬ p ^ 2 ∣ n := by
            intro p hpp h1 h2 hdvd
            apply hbad p _ hdvd
            unfold Pset
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hpp.one_lt.le, Nat.le_floor h2.le⟩, hpp, h1⟩
          have hΩ := omega_eq_nu n (by omega) (y ^ mm) (y ^ UU) hallbig hsq
          have hgoodn : IsGood y n := by
            unfold IsGood
            exact ⟨by rw [hΩ]; exact hnu, hallbig⟩
          rw [ite_eq_left hgoodn]
          calc a n * tgt n ≤ a n * W1 := mul_le_mul_of_nonneg_left htgt_le ha0
            _ ≤ W1 * (a n + ∑ p ∈ Pset y, if p ^ 2 ∣ n then a n else 0) := by nlinarith
      · push Not at hwpos
        have : tgt n ≤ 0 := by rw [htn]; exact hwpos
        have : a n * tgt n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 this
        linarith
    · have htn : tgt n = 0 := by rw [htgt]; unfold ptarget; rw [ite_eq_right hnu]
      rw [htn, mul_zero]; exact hrhs0
  -- summing (U)
  have hUsum : ∑ n ∈ S, a n * tgt n ≤ W1 * (goodSum S a y + sqSum S a y) := by
    refine le_trans (Finset.sum_le_sum hup) (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := S)]
    rfl
  -- assembling
  have hlowS : X * MTs b B ε y - Kp * levelSumB b S a X ⌊y⌋₊ ≤ ∑ n ∈ S, a n * tgt n := by
    have := Finset.sum_le_sum hpt
    rw [hexch, hsplit] at this
    linarith
  have hMTy := hMT y hyM
  have hXMT : X * (cM / Real.log y) ≤ X * MTs b B ε y := mul_le_mul_of_nonneg_left hMTy hX
  have key : (X * (cM / Real.log y) - Kp * levelSumB b S a X ⌊y⌋₊) / W1 ≤ goodSum S a y + sqSum S a y := by
    rw [div_le_iff₀ hW1]
    linarith
  have e : cM / W1 * X / Real.log y - Kp / W1 * levelSumB b S a X ⌊y⌋₊ =
      (X * (cM / Real.log y) - Kp * levelSumB b S a X ⌊y⌋₊) / W1 := by ring
  linarith

/-- **Stage 1, counting form for sets** (`a = 1`), from the weighted form. -/
theorem item_AbsCountSetB_of (h : Item_AbsCountB) : Item_AbsCountSetB := by
  classical
  intro b hb
  obtain ⟨c, hc, K, hK, y₀, H⟩ := h b hb
  refine ⟨c, hc, K, hK, y₀, fun y hy S X hS hX => ?_⟩
  have hmain := H y hy S (fun _ => 1) X hS (fun _ => zero_le_one) hX
  have e1 : goodSum S (fun _ => 1) y = ((S.filter (IsGood y)).card : ℝ) := by
    unfold goodSum
    rw [Finset.sum_boole]
  have e2 : sqSum S (fun _ => 1) y = ∑ p ∈ Pset y, ((S.filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
    unfold sqSum Ad
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_boole]
  rw [e1, e2] at hmain
  exact hmain

end L0232
