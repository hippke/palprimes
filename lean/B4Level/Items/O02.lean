import B4Level.Statements

namespace B4Level.O02
open B4Level

lemma exp_neg_pow3 (x : ℝ) (hx : 0 < x) : Real.exp (-x) * x ^ 3 ≤ 6 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 3
  norm_num [Nat.factorial] at h
  have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h' : x ^ 3 ≤ 6 * Real.exp x := by linarith
  calc Real.exp (-x) * x ^ 3 ≤ Real.exp (-x) * (6 * Real.exp x) :=
        mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
    _ = 6 * (Real.exp (-x) * Real.exp x) := by ring
    _ = 6 := by rw [hprod]; ring

lemma exp_neg_pow2 (x : ℝ) (hx : 0 < x) : Real.exp (-x) * x ^ 2 ≤ 2 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 2
  norm_num [Nat.factorial] at h
  have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h' : x ^ 2 ≤ 2 * Real.exp x := by linarith
  calc Real.exp (-x) * x ^ 2 ≤ Real.exp (-x) * (2 * Real.exp x) :=
        mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
    _ = 2 * (Real.exp (-x) * Real.exp x) := by ring
    _ = 2 := by rw [hprod]; ring

lemma term1 (a B c s : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hs : 0 < s)
    (hcond : 12 * B ≤ a * c ^ 3 * s) : B * Real.exp (-c * s) ≤ (a / 2) / s ^ 2 := by
  have hcs : 0 < c * s := mul_pos hc hs
  have hP : Real.exp (-(c * s)) * (c ^ 3 * s ^ 3) ≤ 6 := by
    have h := exp_neg_pow3 (c * s) hcs
    rw [mul_pow] at h
    exact h
  have e : -c * s = -(c * s) := by ring
  rw [e]
  have key : B * Real.exp (-(c * s)) * (2 * s ^ 2) * (c ^ 3 * s) ≤ a * (c ^ 3 * s) := by
    calc B * Real.exp (-(c * s)) * (2 * s ^ 2) * (c ^ 3 * s)
        = (2 * B) * (Real.exp (-(c * s)) * (c ^ 3 * s ^ 3)) := by ring
      _ ≤ (2 * B) * 6 := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 12 * B := by ring
      _ ≤ a * c ^ 3 * s := hcond
      _ = a * (c ^ 3 * s) := by ring
  have hpos : 0 < c ^ 3 * s := by positivity
  have k2 : B * Real.exp (-(c * s)) * (2 * s ^ 2) ≤ a := le_of_mul_le_mul_right key hpos
  rw [le_div_iff₀ (by positivity)]
  nlinarith [k2]

lemma term2 (a η L : ℝ) (hη : 0 < η) (hL : 0 < L) (hbig : 4 ≤ a * η ^ 2 * L) :
    Real.exp (-(η * L)) ≤ (a / 2) / L := by
  have hx : 0 < η * L := mul_pos hη hL
  have h2 := exp_neg_pow2 (η * L) hx
  have hM : 0 < η ^ 2 * L := by positivity
  have hsq : (η * L) ^ 2 = η ^ 2 * L * L := by ring
  rw [hsq] at h2
  have h3 : Real.exp (-(η * L)) * (η ^ 2 * L * L) ≤ 2 := h2
  have h4 : (Real.exp (-(η * L)) * L * 2) * (η ^ 2 * L) ≤ a * (η ^ 2 * L) := by
    calc (Real.exp (-(η * L)) * L * 2) * (η ^ 2 * L)
        = 2 * (Real.exp (-(η * L)) * (η ^ 2 * L * L)) := by ring
      _ ≤ 2 * 2 := by linarith
      _ = 4 := by norm_num
      _ ≤ a * η ^ 2 * L := hbig
      _ = a * (η ^ 2 * L) := by ring
  have h5 : Real.exp (-(η * L)) * L * 2 ≤ a := le_of_mul_le_mul_right h4 hM
  rw [le_div_iff₀ hL]
  linarith

end B4Level.O02

theorem B4Level.itemO02 : B4Level.ItemO02 := by
  intro a B c η ha hB hc hη
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 12 * B / (a * c ^ 3) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKeq : K * (a * c ^ 3) = 12 * B := by
    rw [hK]; field_simp
  refine ⟨⌈K ^ 2⌉₊ + ⌈4 / (a * η ^ 2)⌉₊ + 1, fun N hN => ?_⟩
  have hN1 : ⌈K ^ 2⌉₊ ≤ N := by omega
  have hN2 : ⌈4 / (a * η ^ 2)⌉₊ ≤ N := by omega
  have hNK : K ^ 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN1)
  have hN4 : 4 / (a * η ^ 2) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN2)
  have hLN : (N : ℝ) ≤ Real.log (B4Level.xN N) := by
    have hlog : Real.log (B4Level.xN N) = (2 * (N : ℝ) + 1) * Real.log 4 := by
      unfold B4Level.xN
      rw [Real.log_pow]
      push_cast; ring
    have h3 : (1 : ℝ) ≤ Real.log 4 := by
      have h0 := Real.log_three_gt_d9
      have h1 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      norm_num at h0 ⊢; linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [hlog]; nlinarith
  have hpos : 0 < 4 / (a * η ^ 2) := by positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (B4Level.xN N) := ⟨_, rfl⟩
  rw [← hLdef] at hLN ⊢
  have hL0 : 0 < L := lt_of_lt_of_le hpos (hN4.trans hLN)
  have hLbig : 4 ≤ a * η ^ 2 * L := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < a * η ^ 2)).1 (hN4.trans hLN)
    calc (4 : ℝ) ≤ L * (a * η ^ 2) := h
      _ = a * η ^ 2 * L := by ring
  have hK2 : K ^ 2 ≤ L := hNK.trans hLN
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hKs : K ≤ Real.sqrt L := by
    calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK0).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hK2
  have hcond : 12 * B ≤ a * c ^ 3 * Real.sqrt L := by
    calc 12 * B = K * (a * c ^ 3) := hKeq.symm
      _ ≤ Real.sqrt L * (a * c ^ 3) := mul_le_mul_of_nonneg_right hKs (by positivity)
      _ = a * c ^ 3 * Real.sqrt L := by ring
  have hLs : L = Real.sqrt L ^ 2 := (Real.sq_sqrt hL0.le).symm
  have t1 := B4Level.O02.term1 a B c (Real.sqrt L) hB hc hs0 hcond
  rw [← hLs] at t1
  have t2 := B4Level.O02.term2 a η L hη hL0 hLbig
  have e2 : B4Level.xN N ^ (-η) = Real.exp (-(η * L)) := by
    rw [Real.rpow_def_of_pos (by unfold B4Level.xN; positivity), hLdef]
    congr 1
    ring
  rw [e2]
  have hsplit : (a / 2) / L + (a / 2) / L = a / L := by ring
  linarith
