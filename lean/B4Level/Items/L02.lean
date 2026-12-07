import B4Level.Statements
import Omega3.Items.L14

namespace B4Level.L02
open Omega3 Palprimes Finset

/-- General form of the regrouping bound (Omega3 L14 without the squarefree restriction). -/
lemma l02_gen (b : ℕ) (g : ℕ → ℝ) (N D : ℕ) (Kt : ℝ) (hb : 2 ≤ b)
    (hKt : ∀ k < bigB b, FareyW b g N D ((k : ℝ) / (bigB b : ℝ)) ≤ Kt) :
    ∑ q ∈ (Icc 1 D).filter (fun q => Nat.Coprime q (bigB b)),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * |RW b g N q| ≤
      ((bigB b).divisors.card : ℝ) * (∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e) * Kt := by
  classical
  have hB : bigB b ≠ 0 := by
    unfold bigB
    have : b < b ^ 3 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ < b ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  set H : ℝ := ∑ e ∈ Icc 1 D, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e / e with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun e _ => by positivity)
  -- step 2: the bound for R
  have hstep2 : ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |RW b g N d| ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
        ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
          ∑ r ∈ (bigB b).divisors, (1 / (r : ℝ)) * ∑ h1 ∈ range r,
            ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : 0 < d := by
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1; omega
    have := l14_R b g N d hb hd1
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    have hinner : ∀ r : ℕ, ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h1 : ℝ) / r + (h2 : ℝ) / d)‖ =
        ∑ h1 ∈ range r, ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
      intro r
      apply Finset.sum_congr rfl; intro h1 _
      apply Finset.sum_congr rfl; intro h2 _
      rw [add_comm]
    simp_rw [hinner] at this
    set T := ∑ r ∈ (bigB b).divisors, (1 / (r : ℝ)) * ∑ h1 ∈ range r,
          ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ with hT
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by positivity
    calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |RW b g N d|
        ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * ((1 / (d : ℝ)) * T) :=
          mul_le_mul_of_nonneg_left this h3
      _ = ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) * T := by ring
  refine hstep2.trans ?_
  -- per (r, h1) bound via regroup
  have hper : ∀ r ∈ (bigB b).divisors, ∀ h1 ∈ range r,
      ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
        ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
          ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ ≤ H * Kt := by
    intro r hr h1 hh1
    have hr0 : 0 < r := Nat.pos_of_mem_divisors hr
    have hreg := regroup D (bigB b) (fun x => ‖fg b g N (x + (h1 : ℝ) / r)‖) (fun t => norm_nonneg _)
    have hKt' : FareyW b g N D ((h1 : ℝ) / r) ≤ Kt := by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hr
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hc; simp at hc; exact absurd hc hB
        · exact h
      have hk : h1 * c < bigB b := by
        rw [hc]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hh1) hc0
      have := hKt (h1 * c) hk
      have e : ((h1 * c : ℕ) : ℝ) / (bigB b : ℝ) = (h1 : ℝ) / r := by
        rw [hc]; push_cast
        have : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
        have : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
        field_simp
      rwa [e] at this
    have hF : ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q (bigB b)),
          ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q) *
            ∑ h ∈ redRes q, ‖fg b g N ((h : ℝ) / q + (h1 : ℝ) / r)‖ = FareyW b g N D ((h1 : ℝ) / r) := by
      unfold FareyW L1farey; rfl
    simp only [hF] at hreg
    refine hreg.trans ?_
    exact mul_le_mul_of_nonneg_left hKt' hH0
  -- swap sums
  have hswap : ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
      ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
        ∑ r ∈ (bigB b).divisors, (1 / (r : ℝ)) * ∑ h1 ∈ range r,
          ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ =
      ∑ r ∈ (bigB b).divisors, (1 / (r : ℝ)) * ∑ h1 ∈ range r,
        ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
          ((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
            ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖ := by
    calc _ = ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)), ∑ r ∈ (bigB b).divisors,
          ∑ h1 ∈ range r, (1 / (r : ℝ)) * (((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
            ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) := by
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h1 _; ring
      _ = ∑ r ∈ (bigB b).divisors, ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
          ∑ h1 ∈ range r, (1 / (r : ℝ)) * (((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
            ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) := Finset.sum_comm
      _ = ∑ r ∈ (bigB b).divisors, ∑ h1 ∈ range r, ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d (bigB b)),
          (1 / (r : ℝ)) * (((3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d / d) *
            ∑ h2 ∈ Ico 1 d, ‖fg b g N ((h2 : ℝ) / d + (h1 : ℝ) / r)‖) := by
          apply Finset.sum_congr rfl; intro r _; exact Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h1 _
          rw [Finset.mul_sum]
  rw [hswap]
  calc _ ≤ ∑ r ∈ (bigB b).divisors, (1 / (r : ℝ)) * ∑ h1 ∈ range r, (H * Kt) := by
        apply Finset.sum_le_sum; intro r hr
        have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_mem_divisors hr
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun h1 hh1 => hper r hr h1 hh1)
    _ = ((bigB b).divisors.card : ℝ) * H * Kt := by
        have : ∀ r ∈ (bigB b).divisors, (1 / (r : ℝ)) * ∑ h1 ∈ range r, (H * Kt) = H * Kt := by
          intro r hr
          have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_mem_divisors hr
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring

end B4Level.L02

theorem B4Level.itemL02 : B4Level.ItemL02 := by
  intro N D Kt hKt
  unfold B4Level.levelAll
  exact B4Level.L02.l02_gen 4 B4Level.g4 N D Kt (by norm_num) hKt
