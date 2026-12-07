import B2Cons.SkelDich

/-! # Skeleton: the weighted linear sieve, `Ω ≤ 4` with prime factors `≥ x^(1/8)`, the second dichotomy -/

set_option linter.style.longLine false

open Finset Real Palprimes
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace B2Cons

open B2Level (xN palSet)
open Palprimes.MT (gB VB gB_nonneg)

lemma mem_primesZU {z u : ℝ} {p : ℕ} : p ∈ primesZU z u ↔ (p.Prime ∧ (p : ℝ) < u) ∧ z ≤ (p : ℝ) := by
  unfold primesZU
  rw [Finset.mem_filter, Palprimes.Greaves.mem_primesBelow]

/-- The main term of the weighted sieve is positive. -/
theorem mainW (A : AllItems) (s₀ v a b : ℝ) (hs : 2 < s₀) (hs4 : s₀ ≤ 4) (hv : 1 / s₀ < v) (hv1 : v < 1) (hb : 0 ≤ b)
    (h0 : 0 ≤ a - b * v)
    (hnum : a * (Real.log (v / (1 - v)) + Real.log (s₀ - 1)) - b * Real.log ((1 - 1 / s₀) / (1 - v)) < Real.log (s₀ - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ y₀ : ℝ, ∀ y ≥ y₀,
      c / Real.log y ≤ ros false y (y ^ (1 / s₀)) - ∑ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v),
        (a - b * (Real.log p / Real.log y)) * gB 2 p * ros true (y / p) (min (y ^ (1 / s₀)) (y / p)) := by
  have ha0 : 0 < 1 / s₀ := by positivity
  set E : ℝ := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  set I : ℝ := ∫ t in (1 / s₀)..v, (a - b * t) / (1 - t) / t with hI
  set M : ℝ := ∫ t in (1 / s₀)..v, (a - b * t) / t with hM
  have hIlt : I < Real.log (s₀ - 1) := by rw [hI, A.W05 s₀ v a b hs hv hv1]; exact hnum
  set δ : ℝ := Real.log (s₀ - 1) - I with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    refine intervalIntegral.integral_nonneg hv.le fun t ht => ?_
    have : b * t ≤ b * v := mul_le_mul_of_nonneg_left ht.2 hb
    exact div_nonneg (by linarith) (by linarith [ht.1])
  set ε : ℝ := E * δ / (4 * (M + 2)) with hε
  have hε0 : 0 < ε := by positivity
  set ρ : ℝ := min (δ / 4) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) one_pos
  have hcont0 : ContinuousOn (fun t : ℝ => a - b * t) (Set.Icc (1 / s₀) v) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hcont2 : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc (1 / s₀) v) := (continuous_const.sub continuous_id).continuousOn
  have hcont1 : ContinuousOn (fun t : ℝ => (a - b * t) / (1 - t)) (Set.Icc (1 / s₀) v) :=
    hcont0.div hcont2 fun t ht h => by have := ht.2; linarith
  obtain ⟨y₁, hy₁1, h1⟩ := A.W03 s₀ v ε hs hs4 hv hv1 hε0
  obtain ⟨y₂, h2⟩ := A.W04 A.W07 (1 / s₀) v ρ _ ha0 hv hv1 hρ0 hcont1
  obtain ⟨y₃, h3⟩ := A.W04 A.W07 (1 / s₀) v 1 (fun t => a - b * t) ha0 hv hv1 one_pos hcont0
  obtain ⟨y₄, hy₄, h4⟩ := Palprimes.E1.VB_log_ge_half 2 le_rfl
  have hκ := Palprimes.MT.kappaB_pos 2
  refine ⟨E * δ / 4 * (Palprimes.MT.kappaB 2 / 2), by positivity, max (max y₁ y₂) (max y₃ y₄), fun y hy => ?_⟩
  have hy1 : y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy2 : y₂ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy3 : y₃ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy4 : y₄ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hyp : 1 < y := lt_of_lt_of_le hy₁1 hy1
  have hL : 0 < Real.log y := Real.log_pos hyp
  have hV : 0 < VB 2 y := Palprimes.MT.VB_pos 2 y
  obtain ⟨g1, g2⟩ := h1 y hy1
  have g3 := h2 y hy2
  have g4 := h3 y hy3
  have g5 := h4 y hy4
  -- the weights
  have hw : ∀ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v), 0 ≤ a - b * (Real.log p / Real.log y) := by
    intro p hp
    obtain ⟨⟨hpp, hpu⟩, -⟩ := mem_primesZU.1 hp
    have ht : Real.log p / Real.log y ≤ v := by
      rw [div_le_iff₀ hL, ← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by exact_mod_cast hpp.pos) hpu.le
    have := mul_le_mul_of_nonneg_left ht hb
    linarith
  have hsum : ∑ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v),
        (a - b * (Real.log p / Real.log y)) * gB 2 p * ros true (y / p) (min (y ^ (1 / s₀)) (y / p)) ≤
      (E * (I + ρ) + ε * (M + 1)) * VB 2 y := by
    calc _ ≤ ∑ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v),
          (E * (gB 2 p * ((a - b * (Real.log p / Real.log y)) / (1 - Real.log p / Real.log y))) +
            ε * (gB 2 p * (a - b * (Real.log p / Real.log y)))) * VB 2 y := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨⟨-, hpu⟩, hpz⟩ := mem_primesZU.1 hp
          have h5 := g2 p hpz hpu
          have h6 := mul_nonneg (hw p hp) (gB_nonneg 2 p)
          refine (mul_le_mul_of_nonneg_left h5 h6).trans (le_of_eq ?_)
          rw [← hE]; ring
      _ = (E * ∑ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v), gB 2 p * ((a - b * (Real.log p / Real.log y)) / (1 - Real.log p / Real.log y)) +
            ε * ∑ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v), gB 2 p * (a - b * (Real.log p / Real.log y))) * VB 2 y := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hV.le
          · exact mul_le_mul_of_nonneg_left g3 hE0.le
          · exact mul_le_mul_of_nonneg_left g4 hε0.le
  have hεM : ε * (M + 2) = E * δ / 4 := by rw [hε]; field_simp
  have hρ4 : E * ρ ≤ E * (δ / 4) := mul_le_mul_of_nonneg_left (min_le_left _ _) hE0.le
  have hmain : E * δ / 4 * VB 2 y ≤ ros false y (y ^ (1 / s₀)) - ∑ p ∈ primesZU (y ^ (1 / s₀)) (y ^ v),
        (a - b * (Real.log p / Real.log y)) * gB 2 p * ros true (y / p) (min (y ^ (1 / s₀)) (y / p)) := by
    have h5 : E * δ / 4 ≤ E * Real.log (s₀ - 1) - ε - (E * (I + ρ) + ε * (M + 1)) := by
      have : E * δ = E * Real.log (s₀ - 1) - E * I := by rw [hδ]; ring
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hV.le
    rw [hE] at h6
    linarith
  refine le_trans ?_ hmain
  rw [div_le_iff₀ hL]
  have h7 : 0 ≤ E * δ / 4 := by positivity
  calc E * δ / 4 * (Palprimes.MT.kappaB 2 / 2) ≤ E * δ / 4 * (VB 2 y * Real.log y) := mul_le_mul_of_nonneg_left g5 h7
    _ = _ := by ring

/-- What the sieve gives for `n`. -/
def WGood (y s₀ v a b : ℝ) (n : ℕ) : Prop :=
  (∀ p ∈ n.primeFactors, y ^ (1 / s₀) ≤ (p : ℝ)) ∧ (∀ p : ℕ, p.Prime → (p : ℝ) < y ^ v → ¬ p ^ 2 ∣ n) ∧
    (open Classical in ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ v), (a - b * (Real.log p / Real.log y)) < 1)

open Classical in
/-- The weighted sieve for the palindromes at level `x^0.314`. -/
theorem countW (A : AllItems) (hS : SquaresB2) (s₀ v a b : ℝ) (hs : 2 < s₀) (hs4 : s₀ ≤ 4) (hv : 1 / s₀ < v) (hv1 : v < 1)
    (hb : 0 ≤ b) (h0 : 0 ≤ a - b * v) (ha1 : a - b / s₀ ≤ 1)
    (hnum : a * (Real.log (v / (1 - v)) + Real.log (s₀ - 1)) - b * Real.log ((1 - 1 / s₀) / (1 - v)) < Real.log (s₀ - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (2 : ℝ) ^ N / N ≤ (((palSet N).filter (WGood (xN N ^ (157 / 500 : ℝ)) s₀ v a b)).card : ℝ) := by
  obtain ⟨c, hc, y₀, h1⟩ := mainW A s₀ v a b hs hs4 hv hv1 hb h0 hnum
  have hs0 : 0 < s₀ := by linarith
  set c₀ : ℝ := 157 / 500 * (1 / (2 * s₀)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨η, hη, N₁, h2⟩ := hS c₀ hc₀0
  obtain ⟨N₂, h3⟩ := pow_saving η hη
  obtain ⟨N₃, h4⟩ := (B2Level.main_level)
  obtain ⟨N₄, h5⟩ := exists_large 2 le_rfl (max (max 1 (4 * |y₀|)) (6 / c))
  obtain ⟨c', hc', N₅, h6⟩ := count_conv (c := c / 2) (by positivity)
  refine ⟨c', hc', max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 1), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN4 : N₄ ≤ N := by omega
  have hN5 : N₅ ≤ N := by omega
  have hN6 : 1 ≤ N := by omega
  refine (h6 N hN5).trans ?_
  have hL := h5 N hN4
  rw [xb_two] at hL
  set x := xN N with hx
  have hx1 : 1 < x := one_lt_pow₀ (by norm_num) (by omega)
  have hx0 : 0 < x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hℓy : 4 * |y₀| ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hℓc : 6 / c ≤ ℓ := le_trans (le_max_right _ _) hL
  have hℓ0 : 0 < ℓ := by linarith
  set y : ℝ := x ^ (157 / 500 : ℝ) with hy
  have hlogy : Real.log y = 157 / 500 * ℓ := by rw [hy, Real.log_rpow hx0]
  have hy1 : 1 < y := Real.one_lt_rpow hx1 (by norm_num)
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hyy : y₀ ≤ y := by
    have h7 := Real.add_one_le_exp (Real.log y)
    rw [Real.exp_log (by linarith), hlogy] at h7
    linarith [le_abs_self y₀, abs_nonneg y₀]
  have hmain := h1 y hyy
  set z : ℝ := y ^ (1 / s₀) with hz
  set u : ℝ := y ^ v with hu
  have hz1 : 1 < z := Real.one_lt_rpow hy1 (by positivity)
  have hs1 : 1 / s₀ ≤ 1 := by rw [div_le_one hs0]; linarith
  have hzy : z ≤ y := by
    calc z ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hs1
      _ = y := Real.rpow_one y
  have huy : u ≤ y := by
    calc u ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hv1.le
      _ = y := Real.rpow_one y
  set X : ℝ := ((palSet N).card : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  set γ : ℕ → ℝ := fun p => a - b * (Real.log p / Real.log y) with hγ
  have hγ1 : ∀ p ∈ primesZU z u, 0 ≤ γ p ∧ γ p ≤ 1 := by
    intro p hp
    obtain ⟨⟨hpp, hpu⟩, hpz⟩ := mem_primesZU.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have t1 : Real.log p / Real.log y ≤ v := by
      rw [div_le_iff₀ hly, ← Real.log_rpow (by linarith)]
      exact Real.log_le_log hp0 hpu.le
    have t2 : 1 / s₀ ≤ Real.log p / Real.log y := by
      rw [le_div_iff₀ hly, ← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by linarith) hpz
    have t3 := mul_le_mul_of_nonneg_left t1 hb
    have t4 := mul_le_mul_of_nonneg_left t2 hb
    have t5 : b * (1 / s₀) = b / s₀ := by ring
    simp only [hγ]
    constructor <;> linarith
  have hsetS : ∀ n ∈ palSet N, n ≠ 0 ∧ Nat.Coprime n 6 := by
    intro n hn
    obtain ⟨g1, -, -, g4⟩ := Palprimes.mem_piStar (b := 2) hn
    have : 1 ≤ 2 ^ (2 * N) := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨by omega, g4⟩
  have key := A.W02 A.W01 (palSet N) X y z u γ hsetS hX0 hz1 hzy huy hγ1
  -- the level
  have hlev : ∑ q ∈ (Icc 1 ⌊y⌋₊).filter (fun q => Nat.Coprime q 6), |(((palSet N).filter fun n => q ∣ n).card : ℝ) - X / q| ≤
      X / ℓ ^ 3 := by
    have h7 := h4 N hN3
    rw [Nat.cast_ofNat] at h7
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) h7
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
  -- the squares
  set Bad := (palSet N).filter fun n => ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < u ∧ p ^ 2 ∣ n with hBad
  have hBadle : (Bad.card : ℝ) ≤ X / ℓ ^ 2 := by
    set Ps := (Icc 1 ⌊x ^ (157 / 500 : ℝ)⌋₊).filter (fun p : ℕ => p.Prime ∧ x ^ c₀ < (p : ℝ)) with hPs
    have h7 : Bad ⊆ Ps.biUnion fun p => (palSet N).filter fun n => p ^ 2 ∣ n := by
      intro n hn
      obtain ⟨hn1, p, hpp, hpz, hpu, hpd⟩ := Finset.mem_filter.1 hn
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.one_lt.le, Nat.le_floor (hpu.le.trans huy)⟩, hpp, ?_⟩,
        Finset.mem_filter.2 ⟨hn1, hpd⟩⟩
      refine lt_of_lt_of_le ?_ hpz
      rw [hz, hy, ← Real.rpow_mul hx0.le]
      refine Real.rpow_lt_rpow_of_exponent_lt hx1 ?_
      rw [hc₀]
      have : 1 / (2 * s₀) < 1 / s₀ := one_div_lt_one_div_of_lt hs0 (by linarith)
      linarith
    have h8 : (Bad.card : ℝ) ≤ ∑ p ∈ Ps, (((palSet N).filter fun n => p ^ 2 ∣ n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h7).trans Finset.card_biUnion_le
    exact h8.trans ((h2 N hN1).trans (h3 N hN2))
  -- the good elements
  set G := (palSet N).filter (WGood y s₀ v a b) with hG
  have hcount : ∑ n ∈ rough (palSet N) z, (1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p) ≤ G.card + Bad.card := by
    calc _ ≤ ∑ n ∈ rough (palSet N) z, ((if n ∈ G then (1 : ℝ) else 0) + (if n ∈ Bad then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          have hn0 := (hsetS n hn1).1
          have hpf : ∀ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), 0 ≤ γ p := by
            intro p hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
            have hpp := Nat.prime_of_mem_primeFactors hp1
            exact (hγ1 p (mem_primesZU.2 ⟨⟨hpp, hp2⟩, hn2 p hpp (Nat.dvd_of_mem_primeFactors hp1)⟩)).1
          have hs0' := Finset.sum_nonneg hpf
          by_cases hB : n ∈ Bad
          · rw [ite_eq_left hB]
            split_ifs <;> linarith
          · by_cases hgn : n ∈ G
            · rw [ite_eq_left hgn, ite_eq_right hB]
              linarith
            · rw [ite_eq_right hB, ite_eq_right hgn]
              have hge : ¬ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < u), γ p < 1 := by
                intro hlt
                refine hgn (Finset.mem_filter.2 ⟨hn1, fun p hp => hn2 p (Nat.prime_of_mem_primeFactors hp)
                  (Nat.dvd_of_mem_primeFactors hp), fun p hpp hpu hpd => hB (Finset.mem_filter.2 ⟨hn1, p, hpp,
                  hn2 p hpp (dvd_trans (dvd_pow_self p two_ne_zero) hpd), hpu, hpd⟩), ?_⟩)
                convert hlt
              push Not at hge
              linarith
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
          refine add_le_add ?_ ?_
          · exact_mod_cast Finset.card_le_card fun n hn => (Finset.mem_filter.1 hn).2
          · exact_mod_cast Finset.card_le_card fun n hn => (Finset.mem_filter.1 hn).2
  have hXm := mul_le_mul_of_nonneg_left hmain hX0
  have e1 : X / ℓ ^ 3 ≤ X / ℓ ^ 2 := div_le_div_of_nonneg_left hX0 (by positivity) (pow_le_pow_right₀ hℓ1 (by norm_num))
  have e2 : X * (c / Real.log y) ≥ c * (X / ℓ) := by
    rw [hlogy]
    have : c / ℓ ≤ c / (157 / 500 * ℓ) := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      linarith
    calc X * (c / (157 / 500 * ℓ)) ≥ X * (c / ℓ) := mul_le_mul_of_nonneg_left this hX0
      _ = c * (X / ℓ) := by ring
  have e3 : 3 * (X / ℓ ^ 2) ≤ c / 2 * (X / ℓ) := by
    rw [div_le_iff₀ hc] at hℓc
    have h8 : 3 * (X / ℓ ^ 2) = 3 / ℓ * (X / ℓ) := by field_simp
    have h9 : 3 / ℓ ≤ c / 2 := by rw [div_le_iff₀ hℓ0]; linarith
    rw [h8]
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  change c / 2 * (X / ℓ) ≤ _
  linarith

/-! ## `Ω ≤ 4` -/

/-- `Ω(n) v - log n/log y ≤ ∑_{p | n, p < y^v} (v - log p/log y)` if no `p² | n` with `p < y^v`. -/
theorem omega_le (y v : ℝ) (hy : 1 < y) (n : ℕ) (hn : n ≠ 0) (hsq : ∀ p : ℕ, p.Prime → (p : ℝ) < y ^ v → ¬ p ^ 2 ∣ n) :
    (Ω n : ℝ) * v - Real.log n / Real.log y ≤
      (open Classical in ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ v), (v - Real.log p / Real.log y)) := by
  classical
  have hL : 0 < Real.log y := Real.log_pos hy
  have hlog : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]; rfl
  have hOm : (Ω n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    unfold Finsupp.sum
    push_cast; rfl
  rw [hOm, hlog, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  split_ifs with hpy
  · have hf : n.factorization p = 1 := by
      have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn).1 hpd
      have h2 : ¬ 2 ≤ n.factorization p := fun h2 => hsq p hpp hpy ((hpp.pow_dvd_iff_le_factorization hn).2 h2)
      omega
    rw [hf]; simp
  · push Not at hpy
    have hlp : v * Real.log y ≤ Real.log p := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpy
    have : v ≤ Real.log p / Real.log y := by rw [le_div_iff₀ hL]; exact hlp
    have hf0 : (0 : ℝ) ≤ n.factorization p := by positivity
    rw [mul_div_assoc]
    nlinarith

theorem palSet_lt {N n : ℕ} (hn : n ∈ palSet N) : n ≠ 0 ∧ (n : ℝ) < xN N := by
  obtain ⟨g1, g2, -, -⟩ := Palprimes.mem_piStar (b := 2) hn
  have : 1 ≤ 2 ^ (2 * N) := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨by omega, ?_⟩
  unfold xN; exact_mod_cast g2

/-- **Omega4CountB2.** -/
theorem omega4CountB2 (A : AllItems) (hS : SquaresB2) : Omega4CountB2 := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := countW A hS (314 / 125) (21 / 25) (3297 / 3985) (785 / 797) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) A.W06
  refine ⟨c, hc, N₀, fun N hN => (h N hN).trans ?_⟩
  have : (palSet N).filter (WGood (xN N ^ (157 / 500 : ℝ)) (314 / 125) (21 / 25) (3297 / 3985) (785 / 797)) ⊆
      (palSet N).filter fun n => Nat.IsAtMostAlmostPrime 4 n ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 8 : ℝ) ≤ (p : ℝ) := by
    intro n hn
    obtain ⟨hn1, g1, g2, g3⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn0, hnx⟩ := palSet_lt hn1
    have hx1 : 1 < xN N := one_lt_pow₀ (by norm_num) (by omega)
    have hx0 : 0 < xN N := by linarith
    set y : ℝ := xN N ^ (157 / 500 : ℝ) with hy
    have hy1 : 1 < y := Real.one_lt_rpow hx1 (by norm_num)
    have hly : 0 < Real.log y := Real.log_pos hy1
    have hlogy : Real.log y = 157 / 500 * Real.log (xN N) := by rw [hy, Real.log_rpow hx0]
    refine Finset.mem_filter.2 ⟨hn1, ⟨hn0, ?_⟩, fun p hp => ?_⟩
    · have h1 := omega_le y (21 / 25) hy1 n hn0 g2
      have h2 : Real.log n / Real.log y < 500 / 157 := by
        rw [div_lt_iff₀ hly, hlogy]
        have := Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnx
        linarith
      have h3 : ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ (21 / 25 : ℝ)), ((21 / 25 : ℝ) - Real.log p / Real.log y) =
          797 / 785 * ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ (21 / 25 : ℝ)),
            ((3297 / 3985 : ℝ) - 785 / 797 * (Real.log p / Real.log y)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [h3] at h1
      by_contra hcon
      push Not at hcon
      have h4 : (5 : ℝ) ≤ Ω n := by exact_mod_cast hcon
      linarith
    · have h1 := g1 p hp
      rwa [hy, ← Real.rpow_mul hx0.le, show (157 / 500 : ℝ) * (1 / (314 / 125)) = 1 / 8 by norm_num] at h1
  exact_mod_cast Finset.card_le_card this

theorem lt_xN_rpow {N n p : ℕ} (hn : n ∈ palSet N) {e : ℝ} (he : 0 < e) (hp : xN N ^ e ≤ (p : ℝ)) : (n : ℝ) ^ e < p := by
  obtain ⟨-, hnx⟩ := palSet_lt hn
  exact lt_of_lt_of_le (Real.rpow_lt_rpow (Nat.cast_nonneg _) hnx he) hp

/-- **Omega4LargeFactorsB2.** -/
theorem omega4LargeFactorsB2 (A : AllItems) (hS : SquaresB2) : Omega4LargeFactorsB2 :=
  infinite_of_count (fun N n => Nat.IsAtMostAlmostPrime 4 n ∧ ∀ p ∈ n.primeFactors, xN N ^ (1 / 8 : ℝ) ≤ (p : ℝ))
    (fun n => Nat.IsAtMostAlmostPrime 4 n ∧ ∀ p ∈ n.primeFactors, (n : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ))
    (fun _ _ _ hn h => ⟨h.1, fun p hp => lt_xN_rpow hn (by norm_num) (h.2 p hp)⟩) (omega4CountB2 A hS)

/-! ## The second dichotomy -/

theorem num2 : (1 / 3 : ℝ) * (Real.log ((449 / 500) / (1 - 449 / 500)) + Real.log (4 - 1)) -
    0 * Real.log ((1 - 1 / 4) / (1 - 449 / 500)) < Real.log (4 - 1) := by
  have h1 : Real.log ((449 / 500 : ℝ) / (1 - 449 / 500)) < Real.log ((4 - 1) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **Dichotomy2CountB2.** -/
theorem dichotomy2CountB2 (A : AllItems) (hS : SquaresB2) : Dichotomy2CountB2 := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := countW A hS 4 (449 / 500) (1 / 3) 0 (by norm_num) le_rfl (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) num2
  refine ⟨c, hc, N₀, fun N hN => (h N hN).trans ?_⟩
  have : (palSet N).filter (WGood (xN N ^ (157 / 500 : ℝ)) 4 (449 / 500) (1 / 3) 0) ⊆
      (palSet N).filter fun n => Dich2 n ∧ ∀ p ∈ n.primeFactors, xN N ^ (157 / 2000 : ℝ) ≤ (p : ℝ) := by
    intro n hn
    obtain ⟨hn1, g1, g2, g3⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn0, hnx⟩ := palSet_lt hn1
    have hx1 : 1 < xN N := one_lt_pow₀ (by norm_num) (by omega)
    have hx0 : 0 < xN N := by linarith
    have hlx : 0 < Real.log (xN N) := Real.log_pos hx1
    set y : ℝ := xN N ^ (157 / 500 : ℝ) with hy
    have hy1 : 1 < y := Real.one_lt_rpow hx1 (by norm_num)
    have hly : 0 < Real.log y := Real.log_pos hy1
    have hlogy : Real.log y = 157 / 500 * Real.log (xN N) := by rw [hy, Real.log_rpow hx0]
    have hlarge : ∀ p ∈ n.primeFactors, xN N ^ (157 / 2000 : ℝ) ≤ (p : ℝ) := fun p hp => by
      have h1 := g1 p hp
      rwa [hy, ← Real.rpow_mul hx0.le, show (157 / 500 : ℝ) * (1 / 4) = 157 / 2000 by norm_num] at h1
    set F := n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y ^ (449 / 500 : ℝ)) with hF
    have hF2 : F.card ≤ 2 := by
      have e : ∑ p ∈ F, ((1 / 3 : ℝ) - 0 * (Real.log p / Real.log y)) = F.card * (1 / 3 : ℝ) := by
        calc _ = ∑ _p ∈ F, (1 / 3 : ℝ) := Finset.sum_congr rfl fun p _ => by ring
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [e] at g3
      have : (F.card : ℝ) < 3 := by linarith
      have : F.card < 3 := by exact_mod_cast this
      omega
    -- at most four prime factors
    have hΩ : Ω n ≤ 4 := by
      have h1 := omega_le y (449 / 500) hy1 n hn0 g2
      have h2 : Real.log n / Real.log y < 500 / 157 := by
        rw [div_lt_iff₀ hly, hlogy]
        have := Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnx
        linarith
      have h3 : ∑ p ∈ F, ((449 / 500 : ℝ) - Real.log p / Real.log y) ≤ ∑ _p ∈ F, (324 / 500 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 := (Finset.mem_filter.1 hp).1
        have h4 : (1 / 4 : ℝ) ≤ Real.log p / Real.log y := by
          rw [le_div_iff₀ hly, ← Real.log_rpow (by linarith)]
          exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) (g1 p hp1)
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      have h5 : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF2
      by_contra hcon
      push Not at hcon
      have h6 : (5 : ℝ) ≤ Ω n := by exact_mod_cast hcon
      linarith
    refine Finset.mem_filter.2 ⟨hn1, ?_, hlarge⟩
    rcases Nat.lt_or_ge (Ω n) 4 with h' | h'
    · exact Or.inl ⟨hn0, by omega⟩
    · refine Or.inr ⟨⟨hn0, by omega⟩, ?_⟩
      rintro d hd ⟨hd0, hd3⟩
      by_contra hcon
      push Not at hcon
      have hsub : d.primeFactors ⊆ F := by
        intro p hp
        refine Finset.mem_filter.2 ⟨Nat.primeFactors_mono hd hn0 hp, lt_of_le_of_lt (hcon p hp) ?_⟩
        rw [hy, ← Real.rpow_mul hx0.le]
        calc (n : ℝ) ^ (7 / 25 : ℝ) < xN N ^ (7 / 25 : ℝ) := Real.rpow_lt_rpow (Nat.cast_nonneg _) hnx (by norm_num)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      have hcard : Ω d = d.primeFactors.card := by
        rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
        unfold Finsupp.sum
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpd : p ∈ d.primeFactors := hp
        have hpp := Nat.prime_of_mem_primeFactors hpd
        have h1 : 1 ≤ d.factorization p := (hpp.dvd_iff_one_le_factorization hd0).1 (Nat.dvd_of_mem_primeFactors hpd)
        have h2 : ¬ 2 ≤ d.factorization p := fun h2 => g2 p hpp (Finset.mem_filter.1 (hsub hpd)).2
          (dvd_trans ((hpp.pow_dvd_iff_le_factorization hd0).2 h2) hd)
        change d.factorization p = 1
        omega
      have h1 := Finset.card_le_card hsub
      have h2 : Ω d = 3 := hd3
      have h3 : 3 ≤ F.card := by rw [← h2, hcard]; exact h1
      omega
  exact_mod_cast Finset.card_le_card this

/-- **Dichotomy2B2.** -/
theorem dichotomy2B2 (A : AllItems) (hS : SquaresB2) : Dichotomy2B2 :=
  infinite_of_count (fun N n => Dich2 n ∧ ∀ p ∈ n.primeFactors, xN N ^ (157 / 2000 : ℝ) ≤ (p : ℝ))
    (fun n => (∀ p ∈ n.primeFactors, (n : ℝ) ^ (157 / 2000 : ℝ) < (p : ℝ)) ∧ Dich2 n)
    (fun _ _ _ hn h => ⟨fun p hp => lt_xN_rpow hn (by norm_num) (h.2 p hp), h.1⟩) (dichotomy2CountB2 A hS)

end B2Cons
