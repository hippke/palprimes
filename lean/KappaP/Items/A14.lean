import KappaP.Statements
import KappaOmega2.SkelLevelK
import Palprimes.Level.DivisorBound

-- A14: the Farey total for the moduli `2x^(1/200) < q ≤ x^(85/167)`, by dyadic blocks.

namespace KappaP.A14

open Finset

lemma coprime_b (b q : ℕ) (hq : Nat.Coprime q (Palprimes.bigB b)) : Nat.Coprime q b :=
  Nat.Coprime.coprime_dvd_right
    (by unfold Palprimes.bigB; exact Nat.dvd_sub (dvd_pow_self b (by norm_num)) dvd_rfl) hq

/-- `Nat.log 2 Y < b(2N+1)` for `Y ≤ b^(2N+1)`. -/
lemma log_le (b N Y : ℕ) (hb : 2 ≤ b) (hY : Y ≤ b ^ (2 * N + 1)) :
    Nat.log 2 Y + 1 ≤ b * (2 * N + 1) := by
  have h2 : b ^ (2 * N + 1) < 2 ^ (b * (2 * N + 1)) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  rcases Nat.eq_zero_or_pos Y with h | h
  · subst h; simp only [Nat.log_zero_right, zero_add]; exact Nat.mul_pos (by omega) (by omega)
  · have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hY h2)
    omega

/-- One dyadic fibre of the Farey sum: bounded by one block of `SaveLevel`. -/
lemma fiber_le (b : ℕ) (F : ℝ → ℂ) (x η C : ℝ) (i : ℕ) (S : Finset ℕ)
    (hx1 : 1 ≤ x) (hη : 0 < η)
    (hC : ∀ n : ℕ, 1 ≤ n → (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n ≤ C * (n : ℝ) ^ (η / 2))
    (hblock : ∀ D : ℕ, x ^ (1 / 200 : ℝ) ≤ D → (D : ℝ) ≤ x ^ (85 / 167 : ℝ) → ∀ β : ℝ,
      KappaP.blockF b F D β ≤ D * x ^ (-η))
    (hS : ∀ q ∈ S, 2 * x ^ (1 / 200 : ℝ) < q ∧ (q : ℝ) ≤ x ^ (85 / 167 : ℝ) ∧ Nat.Coprime q b)
    (β : ℝ) :
    ∑ q ∈ S.filter (fun q => Nat.log 2 q = i),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖
      ≤ C * x ^ (η / 2) * x ^ (-η) := by
  have hC1 : 1 ≤ C := by
    have := hC 1 le_rfl
    simp at this
    linarith
  have hC0 : 0 ≤ C := by linarith
  have hx0 : 0 < x := by linarith
  have hxq : 0 ≤ x ^ (η / 2) := Real.rpow_nonneg hx0.le _
  have hxp : 0 ≤ x ^ (-η) := Real.rpow_nonneg hx0.le _
  have hRHS : 0 ≤ C * x ^ (η / 2) * x ^ (-η) := mul_nonneg (mul_nonneg hC0 hxq) hxp
  have hSpos : ∀ q ∈ S, 0 < q := by
    intro q hq
    have h := (hS q hq).1
    have h0 : 0 ≤ x ^ (1 / 200 : ℝ) := Real.rpow_nonneg hx0.le _
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  have hfacts : ∀ q ∈ S.filter (fun q => Nat.log 2 q = i), 2 ^ i ≤ q ∧ q < 2 * 2 ^ i := by
    intro q hq
    obtain ⟨hqS, hlog⟩ := mem_filter.1 hq
    have hq0 : q ≠ 0 := (hSpos q hqS).ne'
    constructor
    · have := Nat.pow_log_le_self 2 hq0
      rw [hlog] at this; exact this
    · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
      rw [hlog, pow_succ] at h1; omega
  by_cases hne : (S.filter (fun q => Nat.log 2 q = i)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]; exact hRHS
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀S : q₀ ∈ S := (mem_filter.1 hq₀).1
  have hDU : ((2 ^ i : ℕ) : ℝ) ≤ x ^ (85 / 167 : ℝ) := by
    have h1 : ((2 ^ i : ℕ) : ℝ) ≤ q₀ := by exact_mod_cast (hfacts q₀ hq₀).1
    exact le_trans h1 (hS q₀ hq₀S).2.1
  have hDL : x ^ (1 / 200 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
    have h3 : (q₀ : ℝ) < 2 * ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast (hfacts q₀ hq₀).2
    linarith [(hS q₀ hq₀S).1]
  have hDne : ((2 ^ i : ℕ) : ℝ) ≠ 0 := by positivity
  have hDpos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have hc0 : 0 ≤ C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg hC0 hxq) hDpos.le
  -- weight bound on each fibre term
  have hw : ∀ q ∈ S.filter (fun q => Nat.log 2 q = i),
      (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q * ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖
        ≤ C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) * ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖ := by
    intro q hq
    obtain ⟨hqS, _⟩ := mem_filter.1 hq
    have hfq := hfacts q hq
    have hq1 : 1 ≤ q := hSpos q hqS
    have hqR : ((2 ^ i : ℕ) : ℝ) ≤ q := by exact_mod_cast hfq.1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqx : (q : ℝ) ≤ x := le_trans (hS q hqS).2.1 (by
      calc x ^ (85 / 167 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x)
    have hpow : (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q ≤ C * x ^ (η / 2) := by
      have h1 := hC q hq1
      have h2 : (q : ℝ) ^ (η / 2) ≤ x ^ (η / 2) := Real.rpow_le_rpow hqpos.le hqx (by positivity)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC0)
    have hg : 0 ≤ ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ hg
    calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q ≤ C * x ^ (η / 2) / q :=
          div_le_div_of_nonneg_right hpow hqpos.le
      _ ≤ C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hC0 hxq) hDpos hqR
  have hsub : S.filter (fun q => Nat.log 2 q = i) ⊆
      (Ico (2 ^ i) (2 * 2 ^ i)).filter (fun d => Nat.Coprime d b) := by
    intro q hq
    obtain ⟨hqS, _⟩ := mem_filter.1 hq
    have hfq := hfacts q hq
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hfq.1, hfq.2⟩, (hS q hqS).2.2⟩
  have hblockD := hblock (2 ^ i) hDL hDU β
  calc ∑ q ∈ S.filter (fun q => Nat.log 2 q = i),
          (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q * ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖
      ≤ ∑ q ∈ S.filter (fun q => Nat.log 2 q = i),
          C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) * ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖ :=
        Finset.sum_le_sum hw
    _ = C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) *
          ∑ q ∈ S.filter (fun q => Nat.log 2 q = i), ∑ h ∈ Palprimes.redRes q, ‖F ((h : ℝ) / q + β)‖ := by
        rw [Finset.mul_sum]
    _ ≤ C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) *
          ∑ d ∈ (Ico (2 ^ i) (2 * 2 ^ i)).filter (fun d => Nat.Coprime d b),
            ∑ h ∈ Palprimes.redRes d, ‖F ((h : ℝ) / d + β)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    _ = C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) * KappaP.blockF b F (2 ^ i) β := rfl
    _ ≤ C * x ^ (η / 2) / ((2 ^ i : ℕ) : ℝ) * (((2 ^ i : ℕ) : ℝ) * x ^ (-η)) :=
        mul_le_mul_of_nonneg_left hblockD hc0
    _ = C * x ^ (η / 2) * x ^ (-η) := by field_simp

end KappaP.A14

open KappaP KappaP.A14 Finset in
theorem KappaP.itemA14 : KappaP.ItemA14 := by
  intro b a hb hSL
  unfold KappaP.SaveLevel at hSL
  obtain ⟨η, hη, N₁, hN₁⟩ := hSL
  obtain ⟨C, hC⟩ := Palprimes.three_pow_omega_le_rpow (η / 2) (half_pos hη)
  have hC1 : 1 ≤ C := by
    have := hC 1 le_rfl
    simp at this
    linarith
  have hC0 : 0 ≤ C := by linarith
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have hCpos : 0 < (b : ℝ) * C / Real.log b := div_pos (mul_pos hb0 (by linarith)) hlb
  obtain ⟨N₂, hN₂⟩ := KappaOmega2.logx_pow_le_rpow b hb (ζ := η / 4) (by linarith) 1 hCpos
  unfold KappaP.SaveFareyHi
  refine ⟨η / 4, by linarith, max N₁ N₂, ?_⟩
  intro N hN k
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hblock := hN₁ N hN1
  have hpow := hN₂ N hN2
  have hx1 : 1 ≤ KappaOmega2.xx b N := (KappaOmega2.one_lt_xx b N hb).le
  have hx0 : 0 < KappaOmega2.xx b N := by linarith
  have hlogx : Real.log (KappaOmega2.xx b N) = ((2 * N + 1 : ℕ) : ℝ) * Real.log b :=
    KappaOmega2.log_xx b N
  rw [pow_one, hlogx] at hpow
  have hlb' : Real.log b ≠ 0 := hlb.ne'
  have hB : (b : ℝ) * C * ((2 * N + 1 : ℕ) : ℝ) ≤ KappaOmega2.xx b N ^ (η / 4) := by
    have e : (b : ℝ) * C / Real.log b * (((2 * N + 1 : ℕ) : ℝ) * Real.log b)
        = (b : ℝ) * C * ((2 * N + 1 : ℕ) : ℝ) := by
      field_simp
    rw [← e]; exact hpow
  set x := KappaOmega2.xx b N with hx
  unfold KappaP.fareyS
  set β : ℝ := (k : ℝ) / (Palprimes.bigB b : ℝ) with hβ
  set Y := ⌊x ^ (85 / 167 : ℝ)⌋₊ with hY
  set S := (Finset.Ioc ⌊2 * x ^ (1 / 200 : ℝ)⌋₊ Y).filter fun q => Nat.Coprime q (Palprimes.bigB b) with hS
  have hYx : (Y : ℝ) ≤ x := by
    have h1 : (Y : ℝ) ≤ x ^ (85 / 167 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (85 / 167 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have hYN : Y ≤ b ^ (2 * N + 1) := by
    have h : (Y : ℝ) ≤ ((b ^ (2 * N + 1) : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact hYx
    exact_mod_cast h
  have hIb : Nat.log 2 Y + 1 ≤ b * (2 * N + 1) := KappaP.A14.log_le b N Y hb hYN
  have hIR : ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ (b : ℝ) * (2 * N + 1) := by exact_mod_cast hIb
  have hSmem : ∀ q ∈ S, 2 * x ^ (1 / 200 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (85 / 167 : ℝ) ∧
      Nat.Coprime q b := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨hlo, hhi⟩, hcop⟩ := hq
    have h3 : ⌊2 * x ^ (1 / 200 : ℝ)⌋₊ + 1 ≤ q := hlo
    have h4 : ((⌊2 * x ^ (1 / 200 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
    push_cast at h4
    have h5 := Nat.lt_floor_add_one (2 * x ^ (1 / 200 : ℝ))
    have h6a : (q : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hhi
    have h6 : (q : ℝ) ≤ x ^ (85 / 167 : ℝ) := h6a.trans (Nat.floor_le (Real.rpow_nonneg hx0.le _))
    exact ⟨by linarith, h6, KappaP.A14.coprime_b b q hcop⟩
  have hmaps : ∀ q ∈ S, Nat.log 2 q ∈ Finset.range (Nat.log 2 Y + 1) := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Ioc] at hq
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right hq.1.2))
  have hfib : ∀ i ∈ Finset.range (Nat.log 2 Y + 1),
      ∑ q ∈ S.filter (fun q => Nat.log 2 q = i),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q / q *
          ∑ h ∈ Palprimes.redRes q, ‖KappaOmega2.Gg (b ^ (2 * N + 1)) (a N) ((h : ℝ) / q + β)‖
      ≤ C * x ^ (η / 2) * x ^ (-η) :=
    fun i _ => KappaP.A14.fiber_le b (KappaOmega2.Gg (b ^ (2 * N + 1)) (a N)) x η C i S hx1 hη hC hblock hSmem β
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hE1 : x ^ (η / 2) * x ^ (-η) = x ^ (-(η / 2)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hE2 : x ^ (η / 4) * x ^ (-(η / 2)) = x ^ (-(η / 4)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hT0 : 0 ≤ x ^ (-(η / 2)) := Real.rpow_nonneg hx0.le _
  have hB' : (b : ℝ) * C * ((2 * N + 1 : ℕ) : ℝ) * x ^ (-(η / 2)) ≤ x ^ (η / 4) * x ^ (-(η / 2)) :=
    mul_le_mul_of_nonneg_right hB hT0
  have e : C * x ^ (η / 2) * x ^ (-η) = C * x ^ (-(η / 2)) := by
    rw [mul_assoc, hE1]
  rw [e]
  calc ((Nat.log 2 Y + 1 : ℕ) : ℝ) * (C * x ^ (-(η / 2)))
      ≤ (b : ℝ) * (2 * N + 1) * (C * x ^ (-(η / 2))) :=
        mul_le_mul_of_nonneg_right hIR (mul_nonneg hC0 hT0)
    _ = (b : ℝ) * C * ((2 * N + 1 : ℕ) : ℝ) * x ^ (-(η / 2)) := by push_cast; ring
    _ ≤ x ^ (η / 4) * x ^ (-(η / 2)) := hB'
    _ = x ^ (-(η / 4)) := hE2
