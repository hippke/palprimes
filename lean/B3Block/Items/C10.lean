import B3Block.Statements

namespace B3Block.C10
open B3Block Finset

/-- Cell 1 (`y ≤ 1/50`): `r₄ ≤ 14/25 + (25/6) q`, from `√q ≤ (25/6) q + 3/50`. -/
lemma r4_cell1 (y : ℝ) (hq : 0 ≤ y * (1 - y)) : r4 y ≤ 14 / 25 + 25 / 6 * (y * (1 - y)) := by
  have hs := Real.sq_sqrt hq
  have h7 : r7 y ≤ 25 / 6 * (y * (1 - y)) + 3 / 50 := by
    unfold r7
    nlinarith [sq_nonneg (Real.sqrt (y * (1 - y)) - 3 / 25)]
  have hmin : r4 y ≤ 1 / 2 + r7 y := min_le_right _ _
  linarith

/-- Cell 2 (`1/50 ≤ y ≤ 9/200`): `r₄ ≤ 117/200 + (50/17) q`, from `√q ≤ (50/17) q + 17/200`. -/
lemma r4_cell2 (y : ℝ) (hq : 0 ≤ y * (1 - y)) : r4 y ≤ 117 / 200 + 50 / 17 * (y * (1 - y)) := by
  have hs := Real.sq_sqrt hq
  have h7 : r7 y ≤ 50 / 17 * (y * (1 - y)) + 17 / 200 := by
    unfold r7
    nlinarith [sq_nonneg (Real.sqrt (y * (1 - y)) - 17 / 100)]
  have hmin : r4 y ≤ 1 / 2 + r7 y := min_le_right _ _
  linarith

/-- Cell 3: `r₄ ≤ 1/√2 ≤ 70711/100000`. -/
lemma r4_cell3 (y : ℝ) : r4 y ≤ 70711 / 100000 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : (1.41421 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hpos : 0 < Real.sqrt 2 := by linarith
  have hinv : 1 / Real.sqrt 2 ≤ 70711 / 100000 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hmin : r4 y ≤ 1 / Real.sqrt 2 := min_le_left _ _
  linarith

/-- The monotonicity step: `q ≤ (L-1) B_r(L)` once the bracket at `l = 1 + 12y/5` is controlled
by `G ≥ 0` for the upper bound `ρ` of `r₄`. -/
lemma chain (y L r ρ : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) (hL : 1 + 12 / 5 * y ≤ L) (hr : r ≤ ρ)
    (hρ : ρ ≤ 1)
    (hG : 1 - y ≤ 12 / 5 * ((1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - ρ) - 3 / 2 * (y * (1 - y)))) :
    y * (1 - y) ≤ (L - 1) * (L ^ 2 * (L - r) - 3 / 2 * (y * (1 - y))) := by
  have hl1 : 1 ≤ 1 + 12 / 5 * y := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hBl : 0 ≤ (1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - ρ) - 3 / 2 * (y * (1 - y)) := by
    linarith
  -- step A: q ≤ (l - 1) B_ρ(l)
  have hA : y * (1 - y) ≤ (1 + 12 / 5 * y - 1) *
      ((1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - ρ) - 3 / 2 * (y * (1 - y))) := by
    have h := mul_le_mul_of_nonneg_left hG hy0.le
    linarith [h]
  -- step B: B_ρ(l) ≤ B_ρ(L)
  have hl2 : (1 + 12 / 5 * y) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
  have hlr : 0 ≤ (1 + 12 / 5 * y) - ρ := by linarith
  have hBmono : (1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - ρ) ≤ L ^ 2 * (L - ρ) := by
    have e1 : (1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - ρ) ≤ L ^ 2 * (1 + 12 / 5 * y - ρ) :=
      mul_le_mul_of_nonneg_right hl2 hlr
    have e2 : L ^ 2 * (1 + 12 / 5 * y - ρ) ≤ L ^ 2 * (L - ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
    linarith
  have hstep1 : (1 + 12 / 5 * y - 1) *
      ((1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - ρ) - 3 / 2 * (y * (1 - y))) ≤
      (L - 1) * (L ^ 2 * (L - ρ) - 3 / 2 * (y * (1 - y))) := by
    apply mul_le_mul (by linarith) (by linarith) hBl (by linarith)
  -- step C: B_ρ(L) ≤ B_r(L)
  have hstep2 : (L - 1) * (L ^ 2 * (L - ρ) - 3 / 2 * (y * (1 - y))) ≤
      (L - 1) * (L ^ 2 * (L - r) - 3 / 2 * (y * (1 - y))) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : 0 ≤ L ^ 2 * (ρ - r) := mul_nonneg (sq_nonneg L) (by linarith)
    nlinarith
  linarith

/-- Cell 1 polynomial inequality, `0 < y ≤ 1/50`. -/
lemma G1 (y : ℝ) (h0 : 0 < y) (h1 : y ≤ 1 / 50) :
    1 - y ≤ 12 / 5 * ((1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - (14 / 25 + 25 / 6 * (y * (1 - y))))
      - 3 / 2 * (y * (1 - y))) := by
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1), pow_nonneg h0.le 3, pow_nonneg h0.le 4]

/-- Cell 2 polynomial inequality, `1/50 ≤ y ≤ 9/200`. -/
lemma G2 (y : ℝ) (h0 : 1 / 50 ≤ y) (_h1 : y ≤ 9 / 200) :
    1 - y ≤ 12 / 5 * ((1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - (117 / 200 + 50 / 17 * (y * (1 - y))))
      - 3 / 2 * (y * (1 - y))) := by
  have hy0 : 0 ≤ y := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h0) hy0, pow_nonneg hy0 3, pow_nonneg hy0 4]

/-- Cell 3 polynomial inequality, `9/200 ≤ y ≤ 1/2`. -/
lemma G3 (y : ℝ) (h0 : 9 / 200 ≤ y) (_h1 : y ≤ 1 / 2) :
    1 - y ≤ 12 / 5 * ((1 + 12 / 5 * y) ^ 2 * (1 + 12 / 5 * y - 70711 / 100000)
      - 3 / 2 * (y * (1 - y))) := by
  have hy0 : 0 ≤ y := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h0) hy0, pow_nonneg hy0 3]

end B3Block.C10

theorem B3Block.itemC10 : B3Block.ItemC10 := by
  intro y hy0 hy1
  have hq : 0 ≤ y * (1 - y) := by nlinarith
  have hL : 1 + 12 / 5 * y ≤ Real.exp (12 / 5 * y) := by
    have := Real.add_one_le_exp (12 / 5 * y)
    linarith
  rcases le_total y (1 / 50) with h1 | h1
  · have hρ : 14 / 25 + 25 / 6 * (y * (1 - y)) ≤ 1 := by nlinarith
    exact B3Block.C10.chain y _ _ _ hy0 hy1 hL (B3Block.C10.r4_cell1 y hq) hρ
      (B3Block.C10.G1 y hy0 h1)
  · rcases le_total y (9 / 200) with h2 | h2
    · have hρ : 117 / 200 + 50 / 17 * (y * (1 - y)) ≤ 1 := by nlinarith
      exact B3Block.C10.chain y _ _ _ hy0 hy1 hL (B3Block.C10.r4_cell2 y hq) hρ
        (B3Block.C10.G2 y h1 h2)
    · have hρ : (70711 / 100000 : ℝ) ≤ 1 := by norm_num
      exact B3Block.C10.chain y _ _ _ hy0 hy1 hL (B3Block.C10.r4_cell3 y) hρ
        (B3Block.C10.G3 y h2 hy1)
