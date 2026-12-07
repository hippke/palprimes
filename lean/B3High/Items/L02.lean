import B3High.Statements

namespace B3High.L02
open Finset

/-- One squaring step: `⌊a²⌋₄₀ / 2⁴⁰ ≤ x²` when `a / 2⁴⁰ ≤ x`. -/
lemma sq40_le (a : ℕ) (x : ℝ) (h : (a : ℝ) / 2 ^ 40 ≤ x) :
    ((sq40 a : ℕ) : ℝ) / 2 ^ 40 ≤ x ^ 2 := by
  have h1 : ((sq40 a : ℕ) : ℝ) ≤ (a : ℝ) * a / 2 ^ 40 := by
    have := Nat.cast_div_le (α := ℝ) (m := a * a) (n := 2 ^ 40)
    unfold sq40
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (a : ℝ) / 2 ^ 40 := by positivity
  have h2 : ((a : ℝ) / 2 ^ 40) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
  have h3 : ((sq40 a : ℕ) : ℝ) / 2 ^ 40 ≤ ((a : ℝ) / 2 ^ 40) ^ 2 := by
    have e : ((a : ℝ) / 2 ^ 40) ^ 2 = ((a : ℝ) * a / 2 ^ 40) / 2 ^ 40 := by ring
    rw [e]
    gcongr
  linarith

/-- Iterated squaring: `sq40^[n]` gives `x ^ (2 ^ n)`. -/
lemma sq40_chain (n : ℕ) : ∀ (a : ℕ) (x : ℝ), 0 ≤ x → (a : ℝ) / 2 ^ 40 ≤ x →
    ((sq40^[n] a : ℕ) : ℝ) / 2 ^ 40 ≤ x ^ (2 ^ n) := by
  induction n with
  | zero =>
    intro a x _ h
    simpa using h
  | succ n ih =>
    intro a x hx h
    rw [Function.iterate_succ_apply]
    have h1 := sq40_le a x h
    have h2 := ih (sq40 a) (x ^ 2) (by positivity) h1
    have e : x ^ (2 ^ (n + 1)) = (x ^ 2) ^ (2 ^ n) := by
      rw [← pow_mul, pow_succ']
    rw [e]
    exact h2

/-- `expLo` is the 10-fold iterate of `sq40` (definitional). -/
lemma expLo_iter (a : ℕ) : sq40^[10] a = sq40 (sq40 (pow256 a)) := rfl

end B3High.L02

open B3High.L02 in
theorem B3High.itemL02 : B3High.ItemL02 := by
  intro Y
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = Y * 2 ^ 40 / (10 ^ 10 * 1024) + 1 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = 2 ^ 40 * (2 ^ 41 - u) / (2 ^ 41 + u) := ⟨_, rfl⟩
  have hexp : expLo Y = sq40^[10] V := by
    rw [B3High.L02.expLo_iter, hV, hu]
    rfl
  rw [hexp]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (u : ℝ) / 2 ^ 40 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hu' : (u : ℝ) = 2 ^ 40 * t := by rw [ht]; field_simp
  -- y ≤ 1024 t
  have hy : (Y : ℝ) / 10 ^ 10 ≤ 1024 * t := by
    have h1 : Y * 2 ^ 40 < (10 ^ 10 * 1024) * u := by
      rw [hu]
      exact Nat.lt_mul_div_succ _ (by norm_num)
    have key : (Y : ℝ) * 2 ^ 40 ≤ 10 ^ 10 * 1024 * u := by
      exact_mod_cast h1.le
    rw [ht, div_le_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 10)]
    have e : (1024 * ((u : ℝ) / 2 ^ 40)) * 10 ^ 10 = (10 ^ 10 * 1024 * u) / 2 ^ 40 := by ring
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 40)]
    linarith [key]
  -- V / 2⁴⁰ ≤ exp(-t)
  have hVt : (V : ℝ) / 2 ^ 40 ≤ Real.exp (-t) := by
    by_cases hlt : u < 2 ^ 41
    · have hle : u ≤ 2 ^ 41 := le_of_lt hlt
      have hu41 : (u : ℝ) < 2 ^ 41 := by exact_mod_cast hlt
      have ht2 : t < 2 := by
        rw [ht, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 40)]
        linarith
      -- V * (2¹ + u) ≤ 2⁴⁰ (2⁴¹ - u), in ℝ
      have hN : V * (2 ^ 41 + u) ≤ 2 ^ 40 * (2 ^ 41 - u) := by
        rw [hV]
        exact Nat.div_mul_le_self _ _
      have hN' : ((V * (2 ^ 41 + u) : ℕ) : ℝ) ≤ ((2 ^ 40 * (2 ^ 41 - u) : ℕ) : ℝ) := by
        exact_mod_cast hN
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, hu'] at hN'
      push_cast at hN'
      -- V / 2⁴⁰ ≤ (2 - t) / (2 + t)
      have hA : (V : ℝ) / 2 ^ 40 ≤ (2 - t) / (2 + t) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 40) (by linarith : (0 : ℝ) < 2 + t)]
        nlinarith [hN']
      -- (2 - t) / (2 + t) ≤ exp(-t)
      have hE : Real.exp t ≤ (2 + t) / (2 - t) := Real.exp_le_two_add_div_two_sub ht0 ht2
      have h2t : 0 < 2 - t := by linarith
      have hE' : Real.exp t * (2 - t) ≤ 2 + t := by
        rwa [le_div_iff₀ h2t] at hE
      have hprod : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_left hE' (Real.exp_nonneg (-t))
      have hB : (2 - t) / (2 + t) ≤ Real.exp (-t) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 + t)]
        have e2 : Real.exp (-t) * (Real.exp t * (2 - t)) = 2 - t := by
          rw [← mul_assoc, hprod, one_mul]
        linarith [hm, e2]
      linarith [hA, hB]
    · have hz : 2 ^ 41 - u = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
      have hV0 : V = 0 := by rw [hV, hz]; simp
      rw [hV0, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
  have hchain := sq40_chain 10 V (Real.exp (-t)) (Real.exp_nonneg _) hVt
  have hpow : Real.exp (-t) ^ (2 ^ 10) = Real.exp (-(1024 * t)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hpow] at hchain
  have hfin : Real.exp (-(1024 * t)) ≤ Real.exp (-((Y : ℝ) / 10 ^ 10)) :=
    Real.exp_le_exp.mpr (by linarith [hy])
  linarith [hchain, hfin]
