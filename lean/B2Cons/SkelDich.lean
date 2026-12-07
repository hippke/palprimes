import B2Cons.Shape
import B2Cons.SkelSq
import Palprimes.Omega4.Corollaries

/-! # Skeleton: the dichotomy

`many_goodDiv`: a level and the squares give many `n` all of whose divisors are large. -/

set_option linter.style.longLine false

open Finset Real Palprimes
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B2Cons

open Omega3 (UU mm rhoB)
open Shape (Ad sqSum Pset goodSum2 IsGood2 GoodDiv goodDiv_of_isGood2 levelSumB RdB item_AbsCountR2)

/-- `x = b^(2N+1)` -/
noncomputable abbrev xb (b N : ℕ) : ℝ := (b : ℝ) ^ (2 * N + 1)

/-- Level `θ` for the palindromes with `2N+1` digits coprime to `b³ - b`. -/
def LevelHyp (b : ℕ) (θ : ℝ) : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∑ q ∈ (Icc 1 ⌊xb b N ^ θ⌋₊).filter (fun q => Nat.Coprime q (bigB b)),
      (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors q) *
        |(countDvd (piStar b N) q : ℝ) - (#(piStar b N) : ℝ) / q|
    ≤ (#(piStar b N) : ℝ) / (Real.log (xb b N)) ^ 3

/-- Squares of primes in `(x^(θ/85), x^(83θ/85)]`. -/
def SquareHyp (b : ℕ) (θ : ℝ) : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∑ p ∈ (Icc 1 ⌊xb b N ^ (θ * Omega3.UU)⌋₊).filter (fun p : ℕ => p.Prime ∧ xb b N ^ (θ * Omega3.mm) < (p : ℝ)),
      (countDvd (piStar b N) (p ^ 2) : ℝ)
    ≤ (#(piStar b N) : ℝ) / (Real.log (xb b N)) ^ 2

theorem Ad_one (S : Finset ℕ) (d : ℕ) : Ad S (fun _ => 1) d = (countDvd S d : ℝ) := by
  unfold Ad countDvd
  rw [Finset.sum_boole]

theorem exists_large (b : ℕ) (hb : 2 ≤ b) (L₀ : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, L₀ ≤ Real.log (xb b N) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hl : 0 < Real.log b := Real.log_pos hb1
  refine ⟨⌈L₀ / Real.log b⌉₊, fun N hN => ?_⟩
  have h1 : L₀ / Real.log b ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  rw [div_le_iff₀ hl] at h1
  rw [xb, Real.log_pow]
  push_cast
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

open Classical in
/-- **The dichotomy, general form.** Level `θ` and the squares give `≫ #Π*/log x` palindromes `n` all of whose divisors
`d > 1` satisfy `d > x^(θ(83Ω(d) - 82)/85)`. -/
theorem many_goodDiv (b : ℕ) (hb : 2 ≤ b) (θ : ℝ) (hθ : 0 < θ) (HL : LevelHyp b θ) (HS : SquareHyp b θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * ((#(piStar b N) : ℝ) / Real.log (xb b N)) ≤
        (#((piStar b N).filter (fun n => GoodDiv (xb b N ^ θ) n)) : ℝ) := by
  obtain ⟨c, hc, K, hK, y₀, hA⟩ := item_AbsCountR2 b hb
  obtain ⟨N₁, h1⟩ := HL
  obtain ⟨N₂, h2⟩ := HS
  obtain ⟨N₃, h3⟩ := exists_large b hb (max (max 1 (y₀ / θ)) (2 * (K + 1) * θ / c))
  refine ⟨c / (2 * θ), by positivity, max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set x : ℝ := xb b N with hx
  set ℓ : ℝ := Real.log x with hℓ
  have hL := h3 N hN3
  have hℓ1 : 1 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hℓy : y₀ / θ ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hℓK : 2 * (K + 1) * θ / c ≤ ℓ := le_trans (le_max_right _ _) hL
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxθ : x ^ θ = Real.exp (θ * ℓ) := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hyy : y₀ ≤ x ^ θ := by
    rw [div_le_iff₀ hθ] at hℓy
    rw [hxθ]
    have := Real.add_one_le_exp (θ * ℓ)
    linarith
  have hy1 : 1 < x ^ θ := by rw [hxθ]; exact Real.one_lt_exp_iff.2 (by positivity)
  have hlogy : Real.log (x ^ θ) = θ * ℓ := by rw [Real.log_rpow hx0]
  set X : ℝ := (#(piStar b N) : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hSprop : ∀ n ∈ piStar b N, 2 ≤ n ∧ Nat.Coprime n (bigB b) := by
    intro n hn
    obtain ⟨g1, -, -, g4⟩ := Palprimes.mem_piStar hn
    refine ⟨le_trans ?_ g1, g4⟩
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  have h := hA (x ^ θ) hyy (piStar b N) (fun _ => 1) X hSprop (fun _ => zero_le_one) hX0
  -- level
  have hlev : levelSumB b (piStar b N) (fun _ => 1) X ⌊x ^ θ⌋₊ ≤ X / ℓ ^ 3 := by
    refine le_trans ?_ (h1 N hN1)
    unfold levelSumB
    refine le_trans (Finset.sum_le_sum (g := fun d => (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) *
        |(countDvd (piStar b N) d : ℝ) - X / d|) ?_) ?_
    · intro d hd
      obtain ⟨-, -, hcop⟩ := Finset.mem_filter.1 hd
      have hr : rhoB b d = 1 := by unfold rhoB; rw [ite_eq_left hcop]
      unfold RdB
      rw [Ad_one, hr, mul_one]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨h₁, -, h₃⟩ := Finset.mem_filter.1 hd
        exact Finset.mem_filter.2 ⟨h₁, h₃⟩
      · intro d _ _; positivity
  -- squares
  have hsq : sqSum (piStar b N) (fun _ => 1) (x ^ θ) ≤ X / ℓ ^ 2 := by
    refine le_trans (le_of_eq ?_) (h2 N hN2)
    unfold sqSum Pset
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    exact Finset.sum_congr rfl (fun p _ => Ad_one _ _)
  -- the good sum
  have hgood : goodSum2 (piStar b N) (fun _ => 1) (x ^ θ) ≤
      (#((piStar b N).filter (fun n => GoodDiv (x ^ θ) n)) : ℝ) := by
    unfold goodSum2
    rw [Finset.sum_boole]
    have : (piStar b N).filter (fun n => IsGood2 (x ^ θ) n) ⊆ (piStar b N).filter (fun n => GoodDiv (x ^ θ) n) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      refine Finset.mem_filter.2 ⟨hn1, goodDiv_of_isGood2 _ hy1 n ?_ hn2⟩
      have := (hSprop n hn1).1; omega
    exact_mod_cast Finset.card_le_card this
  refine le_trans ?_ hgood
  refine le_trans ?_ h
  rw [hlogy]
  have hℓ0 : 0 < ℓ := by linarith
  have e1 : K * levelSumB b (piStar b N) (fun _ => 1) X ⌊x ^ θ⌋₊ ≤ K * (X / ℓ ^ 3) := mul_le_mul_of_nonneg_left hlev hK
  have e2 : X / ℓ ^ 3 ≤ X / ℓ ^ 2 := by
    apply div_le_div_of_nonneg_left hX0 (by positivity)
    exact pow_le_pow_right₀ hℓ1 (by norm_num)
  have e3 : K * (X / ℓ ^ 3) ≤ K * (X / ℓ ^ 2) := mul_le_mul_of_nonneg_left e2 hK
  have e4 : (K + 1) * (X / ℓ ^ 2) ≤ c / (2 * θ) * (X / ℓ) := by
    rw [div_le_iff₀ hc] at hℓK
    have : (K + 1) * (X / ℓ ^ 2) = (K + 1) / ℓ * (X / ℓ) := by field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ hℓ0 (by positivity)]
    nlinarith
  have e5 : c * X / (θ * ℓ) = c / (2 * θ) * (X / ℓ) + c / (2 * θ) * (X / ℓ) := by field_simp; ring
  rw [e5]
  nlinarith


open B2Level (xN palSet)

lemma xb_two (N : ℕ) : xb 2 N = xN N := by unfold xb xN; rw [Nat.cast_ofNat]

/-- The level of `B2Level`. -/
theorem levelHyp_two : LevelHyp 2 (157 / 500) := B2Level.main_level

/-- `C · 2^N x^(-η) ≤ #palSet / (log x)²` for large `N`. -/
theorem pow_saving (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (2 : ℝ) ^ N * xN N ^ (-η) ≤ ((palSet N).card : ℝ) / Real.log (xN N) ^ 2 := by
  obtain ⟨c, hc, N₁, h1⟩ := card_piStar_lower 2 le_rfl
  obtain ⟨N₂, h2⟩ := exists_large 2 le_rfl (max 1 (6 / (c * η ^ 3)))
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have g1 := h1 N (le_trans (le_max_left _ _) hN)
  have g2 := h2 N (le_trans (le_max_right _ _) hN)
  rw [xb_two] at g2
  rw [Nat.cast_ofNat] at g1
  change c * 2 ^ N ≤ ((palSet N).card : ℝ) at g1
  set ℓ := Real.log (xN N) with hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) g2
  have hℓ2 : 6 / (c * η ^ 3) ≤ ℓ := le_trans (le_max_right _ _) g2
  have hx0 : 0 < xN N := by unfold xN; positivity
  have e : xN N ^ (-η) = (Real.exp (η * ℓ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_def_of_pos hx0, mul_comm]
  have h6 := Real.pow_div_factorial_le_exp (η * ℓ) (by positivity) 3
  have h7 : (η * ℓ) ^ 3 / (Nat.factorial 3 : ℝ) = η ^ 3 * ℓ * ℓ ^ 2 / 6 := by norm_num [Nat.factorial]; ring
  rw [h7] at h6
  rw [div_le_iff₀ (by positivity)] at hℓ2
  have h8 : ℓ ^ 2 / c ≤ Real.exp (η * ℓ) := by
    refine le_trans ?_ h6
    rw [div_le_iff₀ hc]
    nlinarith [sq_nonneg ℓ, mul_le_mul_of_nonneg_right hℓ2 (sq_nonneg ℓ)]
  rw [e, le_div_iff₀ (by positivity)]
  refine le_trans ?_ g1
  have h9 : (Real.exp (η * ℓ))⁻¹ * ℓ ^ 2 ≤ c := by
    rw [inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hc] at h8
    exact h8
  have := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 2 ^ N)
  linarith

theorem squareHyp_two (hS : SquaresB2) : SquareHyp 2 (157 / 500) := by
  obtain ⟨η, hη, N₁, h1⟩ := hS (157 / 500 * mm) (by norm_num [mm])
  obtain ⟨N₂, h2⟩ := pow_saving η hη
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  rw [xb_two]
  refine le_trans ?_ ((h1 N (le_trans (le_max_left _ _) hN)).trans (h2 N (le_trans (le_max_right _ _) hN)))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
  refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor ?_))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num [UU])

/-- `#palSet/log x` against `2^N/N`. -/
theorem count_conv {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c' * (2 : ℝ) ^ N / N ≤ c * ((#(piStar 2 N) : ℝ) / Real.log (xN N)) := by
  obtain ⟨c₁, hc₁, N₁, h1⟩ := card_piStar_lower 2 le_rfl
  refine ⟨c * c₁ / 3, by positivity, max N₁ 1, fun N hN => ?_⟩
  have g1 := h1 N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  rw [Nat.cast_ofNat] at g1
  have hl : Real.log (xN N) = (2 * N + 1) * Real.log 2 := by unfold xN; rw [Real.log_pow]; push_cast; ring
  have hl2 := Real.log_two_gt_d9
  have hl3 := Real.log_two_lt_d9
  have hpos : 0 < Real.log (xN N) := by rw [hl]; positivity
  have hle : Real.log (xN N) ≤ 3 * N := by rw [hl]; nlinarith
  calc c * c₁ / 3 * (2 : ℝ) ^ N / N = c * (c₁ * 2 ^ N / (3 * N)) := by field_simp
    _ ≤ c * (#(piStar 2 N) / (3 * N)) := by gcongr
    _ ≤ c * (#(piStar 2 N) / Real.log (xN N)) := by gcongr

/-- **DivisorsB2.** -/
theorem divisorsB2 (hS : SquaresB2) : DivisorsB2 := by
  classical
  obtain ⟨c, hc, N₁, h1⟩ := many_goodDiv 2 le_rfl (157 / 500) (by norm_num) levelHyp_two (squareHyp_two hS)
  obtain ⟨c', hc', N₂, h2⟩ := count_conv hc
  refine ⟨c', hc', max N₁ N₂, fun N hN => ?_⟩
  have g1 := h1 N (le_trans (le_max_left _ _) hN)
  rw [xb_two] at g1
  refine (h2 N (le_trans (le_max_right _ _) hN)).trans (g1.trans ?_)
  have hx0 : 0 ≤ xN N := by unfold xN; positivity
  have : (piStar 2 N).filter (fun n => GoodDiv (xN N ^ (157 / 500 : ℝ)) n) ⊆ (palSet N).filter (fun n =>
      ∀ d : ℕ, d ∣ n → 1 < d → xN N ^ (157 / 500 * ((83 * (Ω d : ℝ) - 82) / 85)) < (d : ℝ)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    refine Finset.mem_filter.2 ⟨hn1, fun d hd hd1 => ?_⟩
    have h := hn2 d hd hd1
    rw [← Real.rpow_mul hx0] at h
    refine lt_of_le_of_lt (le_of_eq ?_) h
    congr 1
    norm_num [UU, mm]; ring
  exact_mod_cast Finset.card_le_card this

/-- What the divisor condition means for `1 < n < x`. -/
theorem dich_of_div (x : ℝ) (hx : 1 < x) (n : ℕ) (hn : 1 < n) (hnx : (n : ℝ) < x)
    (h : ∀ d : ℕ, d ∣ n → 1 < d → x ^ (157 / 500 * ((83 * (Ω d : ℝ) - 82) / 85)) < (d : ℝ)) :
    Dich n ∧ ∀ p ∈ n.primeFactors, x ^ (1 / 300 : ℝ) < (p : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnx' : ∀ e : ℝ, 0 ≤ e → (n : ℝ) ^ e ≤ x ^ e := fun e he => Real.rpow_le_rpow hn0.le hnx.le he
  have hn00 : n ≠ 0 := by omega
  have h4 : Ω n ≤ 4 := by
    by_contra hcon
    push Not at hcon
    have h1 := h n dvd_rfl hn
    have h2 : x ^ (157 / 500 * ((83 * (Ω n : ℝ) - 82) / 85)) < x ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    have h3 := (Real.rpow_lt_rpow_left_iff hx).1 h2
    have h4 : (5 : ℝ) ≤ Ω n := by exact_mod_cast hcon
    linarith
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge (Ω n) 4 with h' | h'
    · exact Or.inl ⟨hn00, by omega⟩
    · have hΩ : Ω n = 4 := by omega
      refine Or.inr ⟨⟨hn00, hΩ⟩, ?_, ?_⟩
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hp
        have hm0 : m ≠ 0 := by rintro rfl; omega
        have hΩm : Ω m = 3 := by
          have : Ω n = Ω p + Ω m := by rw [hm, ArithmeticFunction.cardFactors_mul hpp.ne_zero hm0]
          rw [ArithmeticFunction.cardFactors_apply_prime hpp] at this
          omega
        have hm1 : 1 < m := by
          rcases Nat.lt_or_ge 1 m with h' | h'
          · exact h'
          · have : m = 1 := by omega
            rw [this] at hΩm; simp at hΩm
        have h1 := h m ⟨p, by rw [hm, mul_comm]⟩ hm1
        rw [hΩm] at h1
        have h2 : (n : ℝ) ^ (77 / 125 : ℝ) < m := by
          refine lt_of_le_of_lt ((hnx' _ (by norm_num)).trans ?_) h1
          exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
        have h5 : (n : ℝ) = p * m := by exact_mod_cast hm
        have hs : 0 < (n : ℝ) ^ (77 / 125 : ℝ) := Real.rpow_pos_of_pos hn0 _
        have e : (n : ℝ) = (n : ℝ) ^ (48 / 125 : ℝ) * (n : ℝ) ^ (77 / 125 : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have h6 : (p : ℝ) * (n : ℝ) ^ (77 / 125 : ℝ) < (n : ℝ) ^ (48 / 125 : ℝ) * (n : ℝ) ^ (77 / 125 : ℝ) := by
          rw [← e]
          calc (p : ℝ) * (n : ℝ) ^ (77 / 125 : ℝ) < p * m := mul_lt_mul_of_pos_left h2 hp0
            _ = n := h5.symm
        exact lt_of_mul_lt_mul_right h6 hs.le
      · rintro d hd ⟨hd0, hd2⟩
        have hd1 : 1 < d := by
          rcases Nat.lt_or_ge 1 d with h' | h'
          · exact h'
          · have : d = 1 := by omega
            rw [this] at hd2; simp at hd2
        have h1 := h d hd hd1
        rw [hd2] at h1
        refine lt_of_le_of_lt ((hnx' _ (by norm_num)).trans ?_) h1
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 := h p (Nat.dvd_of_mem_primeFactors hp) hpp.one_lt
    rw [ArithmeticFunction.cardFactors_apply_prime hpp] at h1
    refine lt_of_le_of_lt ?_ h1
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)

/-- **DichotomyCountB2.** -/
theorem dichotomyCountB2 (hS : SquaresB2) : DichotomyCountB2 := by
  classical
  obtain ⟨c, hc, N₁, h1⟩ := divisorsB2 hS
  refine ⟨c, hc, max N₁ 1, fun N hN => (h1 N (le_trans (le_max_left _ _) hN)).trans ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have : (palSet N).filter (fun n => ∀ d : ℕ, d ∣ n → 1 < d → xN N ^ (157 / 500 * ((83 * (Ω d : ℝ) - 82) / 85)) < (d : ℝ)) ⊆
      (palSet N).filter (fun n => Dich n ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 300 : ℝ) < (p : ℝ)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    refine Finset.mem_filter.2 ⟨hn1, ?_⟩
    obtain ⟨g1, g2, -, -⟩ := Palprimes.mem_piStar (b := 2) hn1
    have h2 : 2 ^ 1 ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine dich_of_div (xN N) (one_lt_pow₀ (by norm_num) (by omega)) n (by omega) ?_ hn2
    unfold xN; exact_mod_cast g2
  exact_mod_cast Finset.card_le_card this

/-- From a count in every large length to infinitely many. -/
theorem infinite_of_count (Q : ℕ → ℕ → Prop) (P : ℕ → Prop) {inst : ∀ N, DecidablePred (Q N)} (hQP : ∀ N, 1 ≤ N → ∀ n ∈ palSet N, Q N n → P n)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (2 : ℝ) ^ N / N ≤ (((palSet N).filter (Q N)).card : ℝ)) :
    {n : ℕ | (Nat.digits 2 n).reverse = Nat.digits 2 n ∧ P n}.Infinite := by
  obtain ⟨c, hc, N₀, h⟩ := h
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  set N := max N₀ (M + 1) with hN
  have hN1 : 1 ≤ N := le_trans (by omega) (le_max_right N₀ (M + 1))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := h N (le_max_left _ _)
  have hpos : (0 : ℝ) < c * (2 : ℝ) ^ N / N := by positivity
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast lt_of_lt_of_le hpos h1)
  obtain ⟨hnP, hnQ⟩ := Finset.mem_filter.1 hn
  obtain ⟨g1, -, g3, -⟩ := Palprimes.mem_piStar (b := 2) hnP
  have h3 : N < 2 ^ N := Nat.lt_two_pow_self
  have h4 : 2 ^ N ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : n ≤ M := hM ⟨g3, hQP N hN1 n hnP hnQ⟩
  have : M + 1 ≤ N := le_max_right _ _
  omega

/-- **DichotomyB2.** -/
theorem dichotomyB2 (hS : SquaresB2) : DichotomyB2 :=
  infinite_of_count (fun N n => Dich n ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 300 : ℝ) < (p : ℝ)) Dich (fun _ _ _ _ h => h.1)
    (dichotomyCountB2 hS)

end B2Cons
