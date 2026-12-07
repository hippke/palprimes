import B2Level.Statements

namespace B2Level.L03
open B2Level Finset

lemma sum_range_11 (f : ℕ → ℕ) :
    ((List.range 11).map f).sum = ∑ k : Fin 11, f k := by
  rw [Fin.sum_univ_eq_sum_range]
  rfl

lemma th1_rpow (r : ℝ) : th1 ^ r = Real.exp (-(43536 / 100000 : ℝ) * r) := by
  unfold th1
  rw [← Real.exp_mul]

lemma th1_rpow_nonneg (r : ℝ) : 0 ≤ th1 ^ r := by
  rw [th1_rpow]
  exact (Real.exp_pos _).le

lemma term_le (hL01 : B3High.ItemL01) (hL02 : B3High.ItemL02) (z : List ℤ) (lz : List ℕ) (P : ℕ)
    (phi : ℕ → ℤ) (hP : 10000 < P) (hlz : lzOK z lz = true)
    (hnorm1 : ((List.range 11).all fun k => !inD z k || decide (expoZ lz P phi k ≤ 0)) = true)
    (k : Fin 11) :
    |zR z k| ^ ((P : ℝ) / 10000) * Real.exp (((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) ≤
      th1 ^ ((P : ℝ) / 10000 - 1) *
        (((if inD z k then B3High.expUp (-expoZ lz P phi k).toNat else 0 : ℕ) : ℝ) / 2 ^ 40) := by
  by_cases hD : inD z k = true
  · have hD_mem : (k : ℕ) ∈ List.range 11 := List.mem_range.2 k.isLt
    have hlz_k := List.all_eq_true.1 hlz (k : ℕ) hD_mem
    have hnorm_k := List.all_eq_true.1 hnorm1 (k : ℕ) hD_mem
    simp only [hD, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hlz_k hnorm_k
    have hz_abs : |zR z k| ≤ (B3High.expLo (lz.getD k 0) : ℝ) / 2 ^ 40 := by
      unfold zR
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 6)]
      have hcast : |(z.getD (k : ℕ) 0 : ℝ)| = ((z.getD (k : ℕ) 0).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hlz_k
    have hz_exp : |zR z k| ≤ Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10)) :=
      hz_abs.trans (hL02 (lz.getD k 0))
    have hp_nonneg : 0 ≤ (P : ℝ) / 10000 := by positivity
    have hpow : |zR z k| ^ ((P : ℝ) / 10000) ≤
        Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000)) := by
      calc |zR z k| ^ ((P : ℝ) / 10000)
          ≤ Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10)) ^ ((P : ℝ) / 10000) :=
            Real.rpow_le_rpow (abs_nonneg _) hz_exp hp_nonneg
        _ = Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000)) := by
            rw [← Real.exp_mul]
    have hexp_mul :
        |zR z k| ^ ((P : ℝ) / 10000) *
            Real.exp (((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) ≤
          Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000) +
            ((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) := by
      calc |zR z k| ^ ((P : ℝ) / 10000) *
              Real.exp (((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10))
          ≤ Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000)) *
              Real.exp (((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000) +
              ((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) := by
            rw [← Real.exp_add]
    have hY_cast : (((-expoZ lz P phi k).toNat : ℕ) : ℝ) = -((expoZ lz P phi k : ℤ) : ℝ) := by
      have hnonneg : 0 ≤ -expoZ lz P phi k := by omega
      have h1 : ((-expoZ lz P phi k).toNat : ℤ) = -expoZ lz P phi k := Int.toNat_of_nonneg hnonneg
      exact_mod_cast h1
    have hid :
        -((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000) +
            ((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10) =
          -(43536 / 100000 : ℝ) * ((P : ℝ) / 10000 - 1) +
            -((((-expoZ lz P phi k).toNat : ℕ) : ℝ) / 10 ^ 14) := by
      rw [hY_cast]
      unfold expoZ h1N
      push_cast
      ring
    have hRHS :
        Real.exp (-((lz.getD (k : ℕ) 0 : ℝ) / 10 ^ 10) * ((P : ℝ) / 10000) +
            ((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) ≤
          th1 ^ ((P : ℝ) / 10000 - 1) *
            ((B3High.expUp (-expoZ lz P phi k).toNat : ℝ) / 2 ^ 40) := by
      rw [hid, Real.exp_add, ← th1_rpow]
      exact mul_le_mul_of_nonneg_left (hL01 (-expoZ lz P phi k).toNat) (th1_rpow_nonneg _)
    simp only [hD, ↓reduceIte]
    exact hexp_mul.trans hRHS
  · have hD_false : inD z k = false := Bool.eq_false_iff.2 hD
    have hz0 : z.getD (k : ℕ) 0 = 0 := by
      unfold inD at hD_false
      simpa using hD_false
    have hzR0 : zR z k = 0 := by
      unfold zR
      rw [hz0]
      simp
    have hp_ne : (P : ℝ) / 10000 ≠ 0 := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      positivity
    simp only [hzR0, abs_zero, Real.zero_rpow hp_ne, zero_mul, hD_false, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, le_refl]

end B2Level.L03

theorem B2Level.itemL03 : B2Level.ItemL03 := by
  intro hL01 hL02 z lz P phi hP hlz hnorm
  unfold B3Block.NormCond
  unfold B2Level.normOK at hnorm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hnorm
  rcases hnorm with ⟨hnorm1, hnorm2⟩
  let e : ℕ → ℕ := fun k => if B2Level.inD z k then B3High.expUp (-B2Level.expoZ lz P phi k).toNat else 0
  have hsum_le :
      ∑ k : Fin 11,
          |B2Level.zR z k| ^ ((P : ℝ) / 10000) *
            Real.exp (((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10)) ≤
        ∑ k : Fin 11,
          B2Level.th1 ^ ((P : ℝ) / 10000 - 1) * ((e k : ℝ) / 2 ^ 40) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact B2Level.L03.term_le hL01 hL02 z lz P phi hP hlz hnorm1 k
  have hsum_eq :
      ∑ k : Fin 11, B2Level.th1 ^ ((P : ℝ) / 10000 - 1) * ((e k : ℝ) / 2 ^ 40) =
        B2Level.th1 ^ ((P : ℝ) / 10000 - 1) * ((∑ k : Fin 11, (e k : ℝ)) / 2 ^ 40) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
  have hsum_e : ∑ k : Fin 11, (e k : ℝ) ≤ (2 ^ 40 : ℝ) := by
    have hnat : ∑ k : Fin 11, e k ≤ 2 ^ 40 := by
      rw [← B2Level.L03.sum_range_11 e]
      exact hnorm2
    exact_mod_cast hnat
  have hdiv_le : (∑ k : Fin 11, (e k : ℝ)) / 2 ^ 40 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hsum_e
  calc ∑ k : Fin 11,
          |B2Level.zR z k| ^ ((P : ℝ) / 10000) *
            Real.exp (((P : ℝ) / 10000 - 1) * ((phi (k : ℕ) : ℝ) / 10 ^ 10))
      ≤ ∑ k : Fin 11, B2Level.th1 ^ ((P : ℝ) / 10000 - 1) * ((e k : ℝ) / 2 ^ 40) := hsum_le
    _ = B2Level.th1 ^ ((P : ℝ) / 10000 - 1) * ((∑ k : Fin 11, (e k : ℝ)) / 2 ^ 40) := hsum_eq
    _ ≤ B2Level.th1 ^ ((P : ℝ) / 10000 - 1) * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le (B2Level.L03.th1_rpow_nonneg _)
    _ = B2Level.th1 ^ ((P : ℝ) / 10000 - 1) := mul_one _
