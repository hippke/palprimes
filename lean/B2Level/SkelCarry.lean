import B2Level.SkelFar

/-! # Skeleton, carries: PF 2.1 and Lemma C (adapted from `B3High.SkelCarry`) -/

set_option linter.style.longLine false

open Finset B3Block
open B3High (I)

namespace B2Level

/-- Row sums of products (BT 1.3, product rule). -/
lemma rowSum_prod (J : AllItems) {H R : ℕ} (κ : Fin R → ℕ) (μ : ∀ i, (Fin (κ i) → ℤ) → ℝ) (b : Fin R → ℝ)
    (h0 : ∀ i v, 0 ≤ μ i v) (hb : ∀ i, ∀ s ∈ relStates, rowSum H (μ i) s ≤ b i) (s) (hs : s ∈ relStates) :
    rowSum H (prodMu κ μ) s ≤ ∏ i, b i := by
  refine le_trans (le_of_eq ?_) (J.C04 J.C15 J.C16 J.C17 H R κ μ b h0 hb s hs)
  unfold rowSum
  refine Finset.sum_bij' (fun v _ => restr κ v) (fun u _ => unrestr κ u) ?_ ?_ ?_ ?_ ?_
  · intro v hv; exact Fintype.mem_piFinset.2 fun i => restr_mem hv i
  · intro u hu; exact unrestr_mem (Fintype.mem_piFinset.1 hu)
  · intro v _; exact unrestr_restr κ v
  · intro u _; exact restr_unrestr κ u
  · intro v _; rw [I.C03 R κ v]; rfl

/-- PF 2.1: the diagonal is at most the row sum at `(0,0)`. -/
lemma nu_le (J : AllItems) {N n : ℕ} (hn : n ≤ N) (μ : (Fin n → ℤ) → ℝ) (h0 : ∀ v, 0 ≤ μ v) :
    nuW 10 N n μ ≤ rowSum 10 μ (0, 0) := by
  have hO : ((0, 0) : ℤ × ℤ) ∈ relStates := by decide +kernel
  unfold nuW rowSum
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  have hr := (J.C14 (List.ofFn v) (0, 0) hO).1.1
  split_ifs with hW
  swap
  · exact mul_nonneg (h0 v) hr
  have hsum : ∑ k : Fin n, v k * palC n k = 0 := by
    have h2 : (2 : ℤ) ^ (N - n) * ∑ k : Fin n, v k * palC n k = Wn N n v := by
      unfold Wn
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : ℕ) < n := k.isLt
      unfold palC
      have e3 : 2 * N - (N - n + k) = (N - n) + (2 * n - k) := by omega
      rw [e3, pow_add, pow_add]
      ring
    rw [hW] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  obtain ⟨s, hs, hacc⟩ := J.C01 n v hsum
  have hd : ∀ d ∈ List.ofFn v, |d| ≤ 10 := by
    intro d hd
    obtain ⟨p, rfl⟩ := (List.mem_ofFn' v d).1 hd
    exact_mod_cast mem_box.1 hv p
  rw [J.C02 _ s hd hs hacc, mul_one]

/-- `ϱ(0) = 1`. -/
lemma rho_zero {β : Fin 11 → ℝ} (hβ : Prob β) : rho (H := 10) β 0 = 1 := by
  unfold rho
  rw [← hβ.2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [Real.sqrt_mul_self (hβ.1 k)]
  · intro l _ hl
    rw [ite_eq_right]
    intro h
    apply hl
    ext
    omega

/-- Lemma C (R 2.2). -/
lemma rowSum_type (J : AllItems) {n : ℕ} {m : Fin (10 + 1) → ℕ} (hn : 1 ≤ n) (hm : m ∈ types 10 n) (s)
    (hs : s ∈ relStates) :
    rowSum 10 (typeMu n m) s ≤ 3 * 10 ^ 6 * ((n : ℝ) + 1) ^ 10 / Neff pen n m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := clsN_pos I hm
  have hsum := sum_of_mem_types hm
  set β : Fin 11 → ℝ := fun k => (m k : ℝ) / (n : ℝ) with hβd
  have hβe : betaOf m = β := by
    funext k
    unfold betaOf
    rw [hsum]
  have hβ : Prob β := hβe ▸ betaOf_prob (by rw [hsum]; omega)
  obtain ⟨L, hL, hfit, hch⟩ := charge_attained J hβ
  obtain ⟨hw, hrow⟩ := J.C10 J.D10 J.C09 L hL
  have row := hrow (rho (H := 10) β) (fun d => (I.C13 10 β d).1) (fun d hd => by
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · rw [Nat.cast_zero, rho_zero hβ]
      unfold tauR tauN
      norm_num
    · exact hfit d hd1 hd)
  have it := J.C05 10 (rho (H := 10) β) (wR L) (Real.exp (gR L)) (fun d => (I.C13 10 β d).2) (Real.exp_pos _).le row n s hs
  have hpen : pen m = n * gR L := by
    unfold pen
    rw [hsum, hβe, hch]
  have hexp : Real.exp (gR L) ^ n = Real.exp (pen m) := by rw [hpen, ← Real.exp_natCast_mul]
  rw [hexp] at it
  have hcoef : 0 ≤ ((n : ℝ) + 1) ^ 10 / clsN n m := div_nonneg (by positivity) hN.le
  calc rowSum 10 (typeMu n m) s
      ≤ ∑ v ∈ box 10 n, ((n : ℝ) + 1) ^ 10 / clsN n m *
          ((∏ j, rho (H := 10) β (v j)) * runW (wR L) s (List.ofFn v)) := by
        unfold rowSum
        refine Finset.sum_le_sum fun v _ => ?_
        have hc := J.C14 (List.ofFn v) s hs
        have h1 := typeMu_le I hn hm v
        have hpr : 0 ≤ ∏ j, rho (H := 10) β (v j) := Finset.prod_nonneg fun j _ => (I.C13 10 β _).2
        calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 hc.1.1
          _ ≤ _ := mul_le_mul_of_nonneg_left (hc.2 (wR L) 1 zero_le_one fun s' hs' => by
              rw [one_mul]; exact (hw s' hs').1) (mul_nonneg hcoef hpr)
          _ = _ := by ring
    _ = ((n : ℝ) + 1) ^ 10 / clsN n m *
          ∑ v ∈ box 10 n, (∏ j, rho (H := 10) β (v j)) * runW (wR L) s (List.ofFn v) := by rw [Finset.mul_sum]
    _ ≤ ((n : ℝ) + 1) ^ 10 / clsN n m * (Real.exp (pen m) * (3 * 10 ^ 6)) := by
        refine mul_le_mul_of_nonneg_left (it.trans ?_) hcoef
        exact mul_le_mul_of_nonneg_left (hw s hs).2 (Real.exp_pos _).le
    _ = _ := by
        unfold Neff
        rw [Real.exp_neg]
        have := Real.exp_pos (pen m)
        field_simp

end B2Level
