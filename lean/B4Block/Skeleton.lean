import B4Block.Statements

/-! # The skeleton: `AllItems → MainAll` (R10 sections 1.3, 4)

Parts: I digit function and polynomial hypothesis, II neighbourhood of the origin, III far part, gluing, Lemma P, targets.
One file on purpose: the size of lake's trace files doubles with every level of imports (see NOTES.md). -/

set_option linter.style.longLine false
set_option exponentiation.threshold 2000

open Finset B3Block

namespace B4Block

/-! # Part I. Digit function, bridge to `B3Block.IsBlock`, polynomial hypothesis -/

/-! ### Bridge -/

lemma two_pi_ne : (2 * Real.pi) ≠ 0 := by positivity

/-- `IsBlock4` is `B3Block.IsBlock` for the function `|G_g|^p`, with the angles `x = 2πy`. -/
theorem isBlock4_iff (p : ℝ) (H K : ℕ) (τ : (Fin K → ℤ) → ℝ) :
    IsBlock4 p H K τ ↔ IsBlock (fun x => digitF4 x ^ p) H K τ := by
  have scale : ∀ (v : Fin K → ℤ) (y : Fin K → ℝ),
      2 * Real.pi * ∑ k, (v k : ℝ) * y k = ∑ k, (v k : ℝ) * (2 * Real.pi * y k) := fun v y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hd : ∀ y : ℝ, digitF4 (2 * Real.pi * y) = ‖Gg y‖ := fun y => by
    unfold digitF4; rw [mul_div_cancel_left₀ _ two_pi_ne]
  constructor
  · intro h
    refine ⟨h.nonneg, h.supp, h.mass, h.symm, fun x => ?_⟩
    have := h.major fun k => x k / (2 * Real.pi)
    simp_rw [scale, mul_div_cancel₀ _ two_pi_ne] at this
    exact this
  · intro h
    refine ⟨h.nonneg, h.supp, h.mass, h.symm, fun y => ?_⟩
    have := h.major fun k => 2 * Real.pi * y k
    simp_rw [hd, ← scale] at this
    exact this

lemma digitF4_nonneg (x : ℝ) : 0 ≤ digitF4 x := norm_nonneg _

lemma digitF4_sq (I : AllItems) (x : ℝ) : digitF4 x ^ 2 = fsq (1 - Real.cos x) := by
  unfold digitF4
  rw [I.F01, mul_div_cancel₀ _ two_pi_ne]

lemma s_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
lemma s_le (x : ℝ) : 1 - Real.cos x ≤ 2 := by linarith [Real.neg_one_le_cos x]

lemma phiS_bounds {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) : 0 ≤ phiS s ∧ phiS s ≤ 1 := by
  unfold phiS
  constructor <;> nlinarith

lemma digitF4_le_exp (I : AllItems) (x : ℝ) : digitF4 x ≤ Real.exp (-(1 / 2) * (1 - Real.cos x)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le ?_
  rw [digitF4_sq I, ← Real.exp_natCast_mul]
  refine (I.F02 _ (s_nonneg x) (s_le x)).trans (Real.exp_le_exp.2 ?_)
  push_cast; linarith

lemma digitF4_marginal (I : AllItems) (x : ℝ) :
    digitF4 x * Real.exp ((1 - Real.cos x) / 40) ≤ phiS (1 - Real.cos x) ^ 2 := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _) ?_
  rw [mul_pow, digitF4_sq I, ← pow_mul, ← Real.exp_natCast_mul]
  refine le_trans (le_of_eq ?_) (I.F04 _ (s_nonneg x) (s_le x))
  congr 2; push_cast; ring

/-! ### The polynomial hypothesis -/

lemma seven (g : Fin 7 → ℝ) : ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  rw [Fin.sum_univ_seven]

lemma modsq6 (z : Fin 7 → ℝ) (θ : ℝ) (c : ℝ) (hc : c = Real.cos θ) :
    ‖trigP (H := 6) z θ‖ ^ 2 =
      (z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4 + z 5 * z 5 + z 6 * z 6)
      + 2 * (z 0 * z 1 + z 1 * z 2 + z 2 * z 3 + z 3 * z 4 + z 4 * z 5 + z 5 * z 6) * c
      + 2 * (z 0 * z 2 + z 1 * z 3 + z 2 * z 4 + z 3 * z 5 + z 4 * z 6) * (2 * c ^ 2 - 1)
      + 2 * (z 0 * z 3 + z 1 * z 4 + z 2 * z 5 + z 3 * z 6) * (4 * c ^ 3 - 3 * c)
      + 2 * (z 0 * z 4 + z 1 * z 5 + z 2 * z 6) * (8 * c ^ 4 - 8 * c ^ 2 + 1)
      + 2 * (z 0 * z 5 + z 1 * z 6) * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c)
      + 2 * (z 0 * z 6) * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) := by
  have h : ‖trigP (H := 6) z θ‖ ^ 2 = ∑ k : Fin 7, ∑ l : Fin 7,
      z k * z l * ch (((k : ℕ) - (l : ℕ)) + ((l : ℕ) - (k : ℕ))) (Real.cos θ) := by
    rw [I3.A01 6 z θ]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [B3Block.cos_diff I3 θ k l (by have := k.2; omega) (by have := l.2; omega)]
  rw [h, ← hc]
  simp only [seven]
  have v : ((0 : Fin 7) : ℕ) = 0 ∧ ((1 : Fin 7) : ℕ) = 1 ∧ ((2 : Fin 7) : ℕ) = 2 ∧ ((3 : Fin 7) : ℕ) = 3 ∧
    ((4 : Fin 7) : ℕ) = 4 ∧ ((5 : Fin 7) : ℕ) = 5 ∧ ((6 : Fin 7) : ℕ) = 6 := by decide
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := v
  simp only [v0, v1, v2, v3, v4, v5, v6]
  norm_num only [ch]
  ring

lemma mod1 (θ : ℝ) : ‖trigP (H := 6) z1 θ‖ ^ 2 = Q1 (Real.cos θ) := by
  have e0 : z1 0 = 1 / 40 := rfl
  have e1 : z1 1 = 3 / 20 := rfl
  have e2 : z1 2 = 13 / 20 := rfl
  have e3 : z1 3 = 3 / 20 := rfl
  have e4 : z1 4 = 1 / 40 := rfl
  have e5 : z1 5 = 0 := rfl
  have e6 : z1 6 = 0 := rfl
  rw [modsq6 z1 θ _ rfl, e0, e1, e2, e3, e4, e5, e6]
  unfold Q1; ring

lemma mod2 (θ : ℝ) : ‖trigP (H := 6) z2 θ‖ ^ 2 = Q2 (Real.cos θ) := by
  have e0 : z2 0 = -1357 / 100000 := rfl
  have e1 : z2 1 = 29 / 100000 := rfl
  have e2 : z2 2 = 5019 / 100000 := rfl
  have e3 : z2 3 = 17623 / 100000 := rfl
  have e4 : z2 4 = 11947 / 20000 := rfl
  have e5 : z2 5 = 7497 / 50000 := rfl
  have e6 : z2 6 = 3967 / 100000 := rfl
  rw [modsq6 z2 θ _ rfl, e0, e1, e2, e3, e4, e5, e6]
  unfold Q2; ring

lemma mod3 (θ : ℝ) : ‖trigP (H := 6) z3 θ‖ ^ 2 = Q3 (Real.cos θ) := by
  have e0 : z3 0 = 4249 / 100000 := rfl
  have e1 : z3 1 = 12943 / 25000 := rfl
  have e2 : z3 2 = 29547 / 100000 := rfl
  have e3 : z3 3 = 15081 / 100000 := rfl
  have e4 : z3 4 = 797 / 25000 := rfl
  have e5 : z3 5 = -1169 / 20000 := rfl
  have e6 : z3 6 = 471 / 20000 := rfl
  rw [modsq6 z3 θ _ rfl, e0, e1, e2, e3, e4, e5, e6]
  unfold Q3; ring

/-- The first polynomial is the tile: `Q1 = φ²`, so `Q1 ≥ f` follows from F04. -/
lemma maj1 (I : AllItems) : Majorises4 Q1 := by
  intro c h1 h2
  have hs0 : 0 ≤ 1 - c := by linarith
  have hs2 : 1 - c ≤ 2 := by linarith
  have e : Q1 c = phiS (1 - c) ^ 2 := by unfold Q1 phiS; ring
  rw [e, ← pow_mul]
  refine le_trans ?_ (I.F04 _ hs0 hs2)
  have hf : 0 ≤ fsq (1 - c) := by
    unfold fsq; exact mul_nonneg (by linarith) (sq_nonneg _)
  exact le_mul_of_one_le_right hf (Real.one_le_exp (by linarith))

lemma digitF4_le_of (I : AllItems) (z : Fin 7 → ℝ) (Q : ℝ → ℝ) (hQ : Majorises4 Q)
    (h : ∀ θ, ‖trigP (H := 6) z θ‖ ^ 2 = Q (Real.cos θ)) (θ : ℝ) : digitF4 θ ≤ ‖trigP (H := 6) z θ‖ ^ 2 := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _) ?_
  rw [digitF4_sq I, h θ]
  exact hQ _ (Real.neg_one_le_cos θ) (Real.cos_le_one θ)

lemma th1_pos : 0 < th1 := by unfold th1; norm_num
lemma th1_le_one : th1 ≤ 1 := by unfold th1; norm_num

theorem poly4 (I : AllItems) : PolyHyp 6 digitF4 (fun _ => 0) th1 := by
  intro p h1 h2
  rcases le_total p (6 / 5) with a | a
  · exact ⟨z1, digitF4_le_of I _ _ (maj1 I) mod1, I3.B01 6 _ _ _ _ _ p th1_pos le_rfl h1 a I.B1.1 I.B1.2⟩
  rcases le_total p (8 / 5) with b | b
  · exact ⟨z2, digitF4_le_of I _ _ I.A2 mod2, I3.B01 6 _ _ _ _ _ p th1_pos (by norm_num) a b I.B2.1 I.B2.2⟩
  · exact ⟨z3, digitF4_le_of I _ _ I.A3 mod3, I3.B01 6 _ _ _ _ _ p th1_pos (by norm_num) b h2 I.B3.1 I.B3.2⟩

/-! # Part II. The neighbourhood of the origin (R10 4.2) -/

/-! ### Constants -/

lemma eta4_pos : 0 < eta4 := by unfold eta4; positivity
lemma eta4_le : eta4 ≤ 1 := by unfold eta4; norm_num

lemma tile4_mem : tile4 ∈ types 4 120 := by
  simp [types, tile4, Fin.sum_univ_five]

/-! ### The tile -/

/-- The tile law `(1 - η) T₁ + η`. -/
noncomputable def tileT4 (x : Fin 120 → ℝ) : ℝ := (1 - eta4) * signAvg (typeT 120 tile4) x + eta4

/-- Its coefficients. -/
noncomputable def tileMu4 (v : Fin 120 → ℤ) : ℝ :=
  (1 - eta4) * signAvgMu (typeMu 120 tile4) v + eta4 * (if v = 0 then 1 else 0)

/-- Its value on one coordinate. -/
noncomputable def rho4 (θ : ℝ) : ℝ := (1 - eta4) * phiS (1 - Real.cos θ) ^ 2 + eta4

lemma tile_pair4 : IsPair 4 120 tileMu4 tileT4 := by
  have := pair_mix2 I3 eta4_pos.le eta4_le (signAvg_pair I3 (I3.P01 4 120 tile4 tile4_mem)) (I3.P07 4 120)
  unfold tileMu4 tileT4
  simpa using this

lemma eta4_le_tileT (x : Fin 120 → ℝ) : eta4 ≤ tileT4 x := by
  have h : 0 ≤ signAvg (typeT 120 tile4) x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (by unfold typeT; positivity)
  have := mul_nonneg (sub_nonneg.2 eta4_le) h
  unfold tileT4; linarith

lemma tileMu4_zero (I : AllItems) : 0 < tileMu4 0 ∧ tileMu4 0 ≤ th1 ^ 120 := by
  have hN := clsN_pos I3 tile4_mem
  have e : tileMu4 0 = (1 - eta4) * (1 / clsN 120 tile4) + eta4 := by
    unfold tileMu4; rw [signAvgMu_zero, I3.T06]; simp
  have hc : clsN 120 tile4 = (Nat.multinomial Finset.univ tile4 : ℝ) := by
    unfold clsN; rw [I3.T01 4 120 tile4 tile4_mem]
  have h10 : eta4 + 1 / clsN 120 tile4 ≤ th1 ^ 120 := by
    rw [hc]; unfold eta4; exact I.N10
  have h1 : 0 < 1 / clsN 120 tile4 := div_pos one_pos hN
  have h2 := eta4_pos
  have h3 := eta4_le
  rw [e]
  have h4 : 0 ≤ (1 - eta4) * (1 / clsN 120 tile4) := mul_nonneg (by linarith) h1.le
  have h5 : 0 ≤ eta4 * (1 / clsN 120 tile4) := mul_nonneg h2.le h1.le
  constructor <;> linarith

attribute [irreducible] tileMu4

lemma tileMu4_pos (I : AllItems) : 0 < tileMu4 0 := by
  obtain ⟨h, -⟩ := tileMu4_zero I
  exact h
lemma tileMu4_le (I : AllItems) : tileMu4 0 ≤ th1 ^ 120 := (tileMu4_zero I).2

lemma tile_single4 (I : AllItems) (x : Fin 120 → ℝ) (j : Fin 120) (hx : ∀ i, i ≠ j → x i = 0) :
    tileT4 x = rho4 (x j) := by
  unfold tileT4 rho4
  rw [signAvg_const _ _ (phiS (1 - Real.cos (x j)) ^ 2)]
  intro e
  rw [I.N02 _ j fun i hi => by rw [hx i hi, mul_zero]]
  rcases Int.units_eq_one_or (e j) with h | h <;> simp [h]

/-- BT Lemma 6 for a tile of general length (general, so that nothing is evaluated at `n = 200`). -/
lemma tile_log_gen (I : AllItems) {n : ℕ} {m : Fin (4 + 1) → ℕ} (hm : m ∈ types 4 n) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (T : (Fin n → ℝ) → ℝ) (hT : ∀ x, T x = (1 - e) * signAvg (typeT n m) x + e) (hT1 : T 0 = 1) (hge : ∀ x, e ≤ T x)
    (x : Fin n → ℝ) :
    ∑ j, Real.log (T fun i => if i = j then x i else 0) - 256 / e ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (T x) := by
  classical
  let p : Option ((Fin n → Fin (4 + 1)) × (Fin n → Fin (4 + 1))) → ℝ := fun o => o.elim e fun q =>
    if q ∈ cls n m ×ˢ cls n m then (1 - e) * (clsN n m ^ 2)⁻¹ else 0
  let g : Option ((Fin n → Fin (4 + 1)) × (Fin n → Fin (4 + 1))) → Fin n → ℝ := fun o j => o.elim 1 fun q =>
    Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j)
  have hexp : ∀ J : Finset (Fin n), ∑ ω, p ω * ∏ j ∈ J, g ω j = T fun j => if j ∈ J then x j else 0 := by
    intro J
    have h1 : ∀ q : (Fin n → Fin (4 + 1)) × (Fin n → Fin (4 + 1)),
        ∏ j, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * (if j ∈ J then x j else 0)) =
        ∏ j ∈ J, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j) := by
      intro q
      refine (Finset.prod_subset_one_on_sdiff (Finset.subset_univ J) ?_ ?_).symm
      · intro j hj
        rw [ite_eq_right (Finset.mem_sdiff.1 hj).2, mul_zero, Real.cos_zero]
      · intro j hj
        rw [ite_eq_left hj]
    have h2 : ∑ q : (Fin n → Fin (4 + 1)) × (Fin n → Fin (4 + 1)), p (some q) * ∏ j ∈ J, g (some q) j =
        ∑ q ∈ cls n m ×ˢ cls n m, (1 - e) * (clsN n m ^ 2)⁻¹ *
          ∏ j ∈ J, Real.cos ((((q.1 j : ℕ) : ℝ) - ((q.2 j : ℕ) : ℝ)) * x j) := by
      refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_).symm
      · intro q hq
        have : p (some q) = 0 := ite_eq_right (Finset.mem_sdiff.1 hq).2
        rw [this, zero_mul]
      · intro q hq
        have : p (some q) = (1 - e) * (clsN n m ^ 2)⁻¹ := ite_eq_left hq
        rw [this]; rfl
    have h3 : p none * ∏ j ∈ J, g none j = e := by
      have : ∀ j ∈ J, g none j = 1 := fun _ _ => rfl
      rw [Finset.prod_eq_one this, mul_one]; rfl
    rw [hT, I3.N01, Fintype.sum_option, h2, h3, ← Finset.mul_sum, Finset.sum_congr rfl fun q _ => h1 q]
    ring
  have hN := B3Block.clsN_pos I3 hm
  have hp0 : ∀ ω, 0 ≤ p ω := by
    rintro (_ | q)
    · exact he0.le
    · simp only [p, Option.elim]
      split_ifs
      · exact mul_nonneg (sub_nonneg.2 he1) (by positivity)
      · exact le_rfl
  have hp1 : ∑ ω, p ω = 1 := by
    have := hexp ∅
    simp only [Finset.prod_empty, mul_one, Finset.notMem_empty, ite_false] at this
    rw [this]; exact hT1
  have hs : ∀ j, 0 ≤ 1 - Real.cos (x j) := fun j => by linarith [Real.cos_le_one (x j)]
  have h := I3.N04 I3.N03 _ n p g (fun j => 4 * (1 - Real.cos (x j))) e he0 hp0 hp1
    (by
      rintro (_ | q) j
      · simp [g]
      · exact Real.abs_cos_le_one _)
    (fun j => mul_nonneg (by norm_num) (hs j))
    (by
      rintro (_ | q) j
      · simp only [g, Option.elim, sub_self, abs_zero]; linarith [hs j]
      · have h5 := I.N05 (((q.1 j : ℕ) : ℤ) - ((q.2 j : ℕ) : ℤ)) (x j) (by
          have h1 := (q.1 j).2; have h2 := (q.2 j).2
          rw [abs_le]; omega)
        push_cast at h5
        refine h5.trans (le_of_eq (by ring)))
    (fun J => by rw [hexp]; exact hge _)
  have e1 : ∑ ω, p ω * ∏ j, g ω j = T x := by rw [hexp]; simp
  have e2 : ∀ j, ∑ ω, p ω * g ω j = T fun i => if i = j then x i else 0 := by
    intro j
    have := hexp {j}
    simpa only [Finset.prod_singleton, Finset.mem_singleton] using this
  rw [e1] at h
  simp_rw [e2] at h
  have e3 : 16 / e ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag,
      4 * (1 - Real.cos (x q.1)) * (4 * (1 - Real.cos (x q.2))) =
      256 / e ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e3] at h
  linarith [(abs_le.1 h).1]

/-- BT Lemma 6 for the tile. -/
lemma tile_log4 (I : AllItems) (x : Fin 120 → ℝ) :
    ∑ j, Real.log (rho4 (x j)) - 256 / eta4 ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin 120)).offDiag,
      (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (tileT4 x) := by
  have h := tile_log_gen I tile4_mem eta4_pos eta4_le tileT4 (fun _ => rfl) tile_pair4.one eta4_le_tileT x
  have e2 : ∀ j, (tileT4 fun i => if i = j then x i else 0) = rho4 (x j) := by
    intro j
    rw [tile_single4 I _ j fun i hi => ite_eq_right hi, ite_eq_left rfl]
  simp_rw [e2] at h
  exact h

/-- BT 6.4: the near-origin law (the tile length is a variable, so that nothing is evaluated). -/
theorem near_gen (I : AllItems) (n b : ℕ) (hb : b = 120) (hn : 1 ≤ n) (tMu : (Fin b → ℤ) → ℝ) (tT : (Fin b → ℝ) → ℝ)
    (hpair : IsPair 4 b tMu tT) (hzero0 : 0 < tMu 0) (hzero : tMu 0 ≤ th1 ^ b) (hge : ∀ y, eta4 ≤ tT y)
    (hlog : ∀ x : Fin b → ℝ, ∑ j, Real.log (rho4 (x j)) - 256 / eta4 ^ 2 *
      ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag, (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (tT x)) :
    ∃ (μ : (Fin (∑ _i : Fin n, b) → ℤ) → ℝ) (T : (Fin (∑ _i : Fin n, b) → ℝ) → ℝ),
      IsPair 4 (∑ _i : Fin n, b) μ T ∧ (∀ x, 0 ≤ T x) ∧ 0 < μ 0 ∧ μ 0 ≤ th1 ^ (∑ _i : Fin n, b) ∧
      ∀ x, Sx x ≤ dlt4 * ((∑ _i : Fin n, b : ℕ) : ℝ) → Fprod digitF4 x * Real.exp (Sx x / 80) ≤ T x := by
  have he := eta4_pos
  have hbr : (b : ℝ) = 120 := by rw [hb]; norm_num
  have h8 := I3.N08 I3.N06 (I3.N07 I3.T13) n b tT (fun θ => Real.log (rho4 θ)) (256 / eta4 ^ 2) (by omega) hn (by positivity)
    (fun y => lt_of_lt_of_le he (hge y)) hlog
  refine ⟨permAvgMu (prodMu (fun _ : Fin n => b) fun _ => tMu), permAvg (prodT (fun _ : Fin n => b) fun _ => tT),
    B3Block.permAvg_pair I3 (I3.P02 4 n _ _ _ fun _ => hpair), fun x => (h8 x).1.le, ?_, ?_, ?_⟩
  · rw [B3Block.permAvgMu_zero]
    exact Finset.prod_pos fun i _ => hzero0
  · rw [B3Block.permAvgMu_zero]
    unfold prodMu
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (hpair).nonneg _) fun i _ => hzero
  · intro x hx
    obtain ⟨hpos, hle⟩ := h8 x
    have hf0 : ∀ θ, 0 ≤ digitF4 θ := digitF4_nonneg
    have hFn : 0 ≤ Fprod digitF4 x := Finset.prod_nonneg fun j _ => hf0 (x j)
    rcases hFn.eq_or_lt with hF | hF
    · rw [← hF, zero_mul]; exact hpos.le
    have hfk : ∀ k, 0 < digitF4 (x k) := fun k => by
      refine lt_of_le_of_ne (hf0 _) fun h0 => ?_
      unfold Fprod at hF
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0.symm] at hF
      exact lt_irrefl _ hF
    have hmarg : ∀ k, Real.log (digitF4 (x k)) + (1 - Real.cos (x k)) / 40 ≤ Real.log (rho4 (x k)) := by
      intro k
      set s := 1 - Real.cos (x k) with hs
      have h9 : digitF4 (x k) * Real.exp (s / 40) ≤ phiS s ^ 2 := digitF4_marginal I (x k)
      have hr : phiS s ^ 2 ≤ rho4 (x k) := by
        unfold rho4
        rw [← hs]
        obtain ⟨p0, p1⟩ := phiS_bounds (s_nonneg (x k)) (s_le (x k))
        have h1 : phiS s ^ 2 ≤ 1 := pow_le_one₀ p0 p1
        nlinarith [eta4_pos]
      calc _ = Real.log (digitF4 (x k) * Real.exp (s / 40)) := by
            rw [Real.log_mul (hfk k).ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ _ := Real.log_le_log (mul_pos (hfk k) (Real.exp_pos _)) (h9.trans hr)
    have hsum : Real.log (Fprod digitF4 x) + Sx x / 40 ≤ ∑ k, Real.log (rho4 (x k)) := by
      unfold Fprod Sx
      rw [Real.log_prod fun k _ => (hfk k).ne', Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hmarg k
    have hS0 : 0 ≤ Sx x := Finset.sum_nonneg fun k _ => by linarith [Real.cos_le_one (x k)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK : ((∑ _i : Fin n, b : ℕ) : ℝ) = n * 120 := by push_cast; simp [hbr]
    have hrem : 256 / eta4 ^ 2 * ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * Sx x ^ 2 ≤ Sx x / 80 := by
      rw [hK] at hx
      rw [hbr]
      have hden : (0 : ℝ) < (n : ℝ) * 120 - 1 := by linarith
      have e1 : dlt4 = eta4 ^ 2 / 5000000 := by unfold dlt4 eta4; norm_num
      rw [e1] at hx
      have hx' : Sx x * 5000000 ≤ eta4 ^ 2 * (n * 120) := by
        have := mul_le_mul_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 5000000)
        calc _ ≤ _ := this
          _ = _ := by field_simp
      rw [div_mul_eq_mul_div, div_le_iff₀ hden, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 : Sx x * (Sx x * 5000000) ≤ Sx x * (eta4 ^ 2 * (n * 120)) := mul_le_mul_of_nonneg_left hx' hS0
      have h4 : Sx x * eta4 ^ 2 * (n * 120) ≤ Sx x * eta4 ^ 2 * (2 * (n * 120 - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hfin : Real.log (Fprod digitF4 x) + Sx x / 80 ≤
        Real.log (permAvg (prodT (fun _ : Fin n => b) fun _ => tT) x) := by
      refine le_trans ?_ hle
      linarith
    have := Real.exp_le_exp.2 hfin
    rwa [Real.exp_add, Real.exp_log hF, Real.exp_log hpos] at this

theorem near (I : AllItems) (n b : ℕ) (hb : b = 120) (hn : 1 ≤ n) :
    ∃ (μ : (Fin (∑ _i : Fin n, b) → ℤ) → ℝ) (T : (Fin (∑ _i : Fin n, b) → ℝ) → ℝ),
      IsPair 4 (∑ _i : Fin n, b) μ T ∧ (∀ x, 0 ≤ T x) ∧ 0 < μ 0 ∧ μ 0 ≤ th1 ^ (∑ _i : Fin n, b) ∧
      ∀ x, Sx x ≤ dlt4 * ((∑ _i : Fin n, b : ℕ) : ℝ) → Fprod digitF4 x * Real.exp (Sx x / 80) ≤ T x := by
  have hb' := hb
  subst hb'
  have h0 := tileMu4_pos I
  have h1 := tileMu4_le I
  exact near_gen I n _ hb hn tileMu4 tileT4 tile_pair4 h0 h1 eta4_le_tileT (tile_log4 I)

/-! # Part III. Far part, gluing, Lemma P, targets -/

/-! ### The far part -/

/-- No penalty: `N^eff = N`. -/
abbrev pen0 : (Fin (6 + 1) → ℕ) → ℝ := fun _ => 0

lemma th1_log : -1 ≤ Real.log th1 := by
  rw [Real.le_log_iff_exp_le th1_pos, Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) th1_pos]
  unfold th1
  linarith [Real.exp_one_gt_d9]

lemma farData4 (I : AllItems) : FarData 6 digitF4 (fun _ => 0) pen0 th1 (1 / 2000) 1 0 0 where
  f0 := digitF4_nonneg
  th := th1_pos
  eta := by norm_num
  h0 := one_pos
  hth := th1_log
  poly := poly4 I
  pen0 := fun _ => le_rfl
  penle := fun m => by simp
  Ph0 := le_rfl
  penub := fun n m _ => by simp
  pencen := fun _ => rfl

/-- The largest type class has at least `(H+1)^n / (n+1)^H` elements. -/
lemma big_class (H n : ℕ) : ∃ m ∈ types H n, ((H : ℝ) + 1) ^ n ≤ clsN n m * ((n : ℝ) + 1) ^ H := by
  obtain ⟨m, hm, hmax⟩ := (types H n).exists_max_image (fun m => clsN n m) (types_nonempty I3 n)
  refine ⟨m, hm, ?_⟩
  have h := I3.T03 H n (fun _ => 1) (fun _ => 0)
  have e1 : ‖trigP (H := H) (fun _ => 1) 0‖ = (H : ℝ) + 1 := by
    have : trigP (H := H) (fun _ => 1) 0 = (((H : ℝ) + 1 : ℝ) : ℂ) := by simp [trigP]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Finset.prod_const, e1, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  have hN0 : 0 ≤ clsN n m := Nat.cast_nonneg _
  calc _ ≤ ∑ m' ∈ types H n, clsN n m := Finset.sum_le_sum fun m' hm' => by
        have hT : typeT n m' (fun _ => 0) ≤ 1 := (I3.P08 H n _ _ (I3.P01 H n m' hm')).1 _
        have hS : ‖typeS n m' (fun _ => 0)‖ ≤ 1 := by
          unfold typeT at hT
          exact (sq_le_one_iff₀ (norm_nonneg _)).1 hT
        have hM : 0 ≤ clsN n m' := Nat.cast_nonneg _
        have : (∏ k : Fin (H + 1), |(1 : ℝ)| ^ m' k) = 1 := by simp
        rw [this, one_mul]
        exact (mul_le_of_le_one_right hM hS).trans (hmax m' hm')
    _ = ((types H n).card : ℝ) * clsN n m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (I3.T02 H n) hN0

/-! ### Size of `K` -/

/-- All facts about the sub-blocks that the gluing needs. -/
structure Cut4 {R : ℕ} (κ : Fin R → ℕ) (k : ℕ) : Prop where
  big : 10 ^ 116 ≤ k
  lo : ∀ i, k ≤ κ i
  hi : ∀ i, κ i ≤ k + 1
  R1 : R ≤ k + 2
  sq : k * k ≤ ∑ i, κ i

lemma exists_cut4 (K : ℕ) (hK : 10 ^ 232 ≤ K) :
    ∃ (R : ℕ) (κ : Fin R → ℕ) (k : ℕ), K = ∑ i, κ i ∧ Cut4 κ k := by
  obtain ⟨R, κ, hs, hb, -, hR2⟩ := I3.K01 K (le_trans (by norm_num) hK)
  refine ⟨R, κ, K.sqrt, hs, ⟨?_, fun i => (hb i).1, fun i => (hb i).2, hR2, ?_⟩⟩
  · rw [Nat.le_sqrt]
    exact le_trans (by norm_num) hK
  · rw [← hs]; exact Nat.sqrt_le K

section glue
variable {R : ℕ} {κ : Fin R → ℕ} {k : ℕ}

lemma Cut4.kreal (C : Cut4 κ k) : (10 : ℝ) ^ 116 ≤ k := by exact_mod_cast C.big

lemma Cut4.two_le (C : Cut4 κ k) (i : Fin R) : 2 ≤ κ i :=
  le_trans (le_trans (by norm_num) C.big) (C.lo i)

lemma Cut4.sqr (C : Cut4 κ k) : (k : ℝ) ^ 2 ≤ ((∑ i, κ i : ℕ) : ℝ) := by
  rw [pow_two]; exact_mod_cast C.sq

/-- BT Lemma 4. -/
lemma Cut4.farTot (C : Cut4 κ k) (I : AllItems) {θ : ℝ} (hθ : th1 ≤ θ) : 1 ≤ farTot (H := 6) pen0 θ κ := by
  refine one_le_farTot I3 (lt_of_lt_of_le th1_pos hθ) κ fun i => ?_
  obtain ⟨m, hm, h7⟩ := big_class 6 (κ i)
  refine ⟨m, hm, ?_⟩
  have h3 := I.K03 (κ i) (le_trans (le_trans (by norm_num) C.big) (C.lo i))
  have hN : Neff pen0 (κ i) m = clsN (κ i) m := by unfold Neff; simp
  have hc := clsN_pos I3 hm
  rw [hN]
  have hp : (0 : ℝ) < ((κ i : ℝ) + 1) ^ 6 := by positivity
  have hq : 0 < th1 ^ κ i := pow_pos th1_pos _
  have h6 : ((κ i : ℝ) + 1) ^ 6 ≤ (clsN (κ i) m * th1 ^ κ i) * ((κ i : ℝ) + 1) ^ 6 := by
    calc _ ≤ _ := h3
      _ = 7 ^ κ i * th1 ^ κ i := mul_pow _ _ _
      _ ≤ clsN (κ i) m * ((κ i : ℝ) + 1) ^ 6 * th1 ^ κ i := by
          refine mul_le_mul_of_nonneg_right ?_ hq.le
          norm_num at h7 ⊢
          exact h7
      _ = _ := by ring
  have h8 : 1 ≤ clsN (κ i) m * th1 ^ κ i := by
    by_contra hlt
    push Not at hlt
    nlinarith
  exact h8.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ th1_pos.le hθ _) hc.le)

lemma dlt4_pos : 0 < dlt4 := by unfold dlt4; positivity

/-- The exponent in the far case. -/
lemma Cut4.exponent (C : Cut4 κ k) (I : AllItems) :
    Real.log 100000 ≤ dlt4 / 2 * (1 / 2000) / (1 + 1 / 2000) * ((∑ i, κ i : ℕ) : ℝ)
        - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 6) - (Real.log (((6 : ℕ) : ℝ) + 1) + 0) * ((k : ℝ) + 1) := by
  have hk := C.kreal
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h6 := I.K06 k hk
  have hl0 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlog : ∑ i, Real.log (((κ i : ℝ) + 1) ^ 6) ≤ 6 * ((k : ℝ) + 2) * Real.log (k + 2) := by
    calc _ ≤ ∑ _i : Fin R, 6 * Real.log ((k : ℝ) + 2) := Finset.sum_le_sum fun i _ => by
          rw [Real.log_pow]
          push_cast
          have : (κ i : ℝ) ≤ k + 1 := by exact_mod_cast C.hi i
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num)
      _ = R * (6 * Real.log ((k : ℝ) + 2)) := by simp
      _ ≤ ((k : ℝ) + 2) * (6 * Real.log ((k : ℝ) + 2)) := by
          have : (R : ℝ) ≤ k + 2 := by exact_mod_cast C.R1
          gcongr
      _ = _ := by ring
  have hc : (1 : ℝ) / 10 ^ 111 ≤ dlt4 / 2 * (1 / 2000) / (1 + 1 / 2000) := by
    unfold dlt4; norm_num
  have hcK : 1 / 10 ^ 111 * (k : ℝ) ^ 2 ≤ dlt4 / 2 * (1 / 2000) / (1 + 1 / 2000) * ((∑ i, κ i : ℕ) : ℝ) :=
    mul_le_mul hc C.sqr (by positivity) (le_trans (by positivity) hc)
  have h7 : ((6 : ℕ) : ℝ) + 1 = 7 := by norm_num
  rw [h7]
  linarith

/-- The polynomial factors. -/
lemma Cut4.poly (C : Cut4 κ k) (I : AllItems) :
    ∏ i, (((κ i : ℝ) + 1) ^ 6 * 1) ≤ Real.exp (1 / 10 ^ 6) ^ (∑ i, κ i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  rw [← Real.exp_natCast_mul, mul_one]
  have h1 : (κ i : ℝ) ≤ k + 1 := by exact_mod_cast C.hi i
  have h2 : (k : ℝ) ≤ κ i := by exact_mod_cast C.lo i
  refine (pow_le_pow_left₀ (by positivity) (by linarith : (κ i : ℝ) + 1 ≤ k + 2) 6).trans
    ((I.K07 k C.kreal).trans (Real.exp_le_exp.2 ?_))
  linarith

lemma near_K4 (I : AllItems) (K : ℕ) (h120 : 120 ∣ K) (hK : 1 ≤ K) :
    ∃ (μ : (Fin K → ℤ) → ℝ) (T : (Fin K → ℝ) → ℝ), IsPair 4 K μ T ∧ (∀ x, 0 ≤ T x) ∧ 0 < μ 0 ∧ μ 0 ≤ th1 ^ K ∧
      ∀ x, Sx x ≤ dlt4 * (K : ℝ) → Fprod digitF4 x * Real.exp (Sx x / 80) ≤ T x := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 120 := ⟨_, rfl⟩
  rw [← hb] at h120
  obtain ⟨n, rfl⟩ := h120
  have e : b * n = ∑ _i : Fin n, b := by simp [mul_comm]
  rw [e]
  exact near I n b hb (Nat.pos_of_mul_pos_left (by omega : 0 < b * n))

/-- R10 4.3: the glued law is a block (`α = 10⁻⁵`). -/
lemma glue4 (C : Cut4 κ k) (I : AllItems)
    (hW : 1 ≤ B3Block.farTot (H := 6) pen0 (th1 * Real.exp (1 / 2000)) κ)
    {μ : (Fin (∑ i, κ i) → ℤ) → ℝ} {T : (Fin (∑ i, κ i) → ℝ) → ℝ} (hp : IsPair 4 (∑ i, κ i) μ T) (hT0 : ∀ x, 0 ≤ T x)
    (hT : ∀ x, Sx x ≤ dlt4 * ((∑ i, κ i : ℕ) : ℝ) → Fprod digitF4 x * Real.exp (Sx x / 80) ≤ T x) :
    IsBlock digitF4 6 (∑ i, κ i) fun v =>
      (1 - 1 / 100000) * μ v + 1 / 100000 * farMu (H := 6) pen0 (th1 * Real.exp (1 / 2000)) κ v := by
  have P := farData4 I
  have hθ : 0 < th1 * Real.exp (1 / 2000) := mul_pos P.th (Real.exp_pos _)
  have hfar := far_pair I3 hθ hW
  have hpair := pair_mix2 I3 (α := 1 / 100000) (by norm_num) (by norm_num) (I3.P06 4 6 _ _ _ (by norm_num) hp) hfar
  refine (I3.P08 6 _ _ _ hpair).2 digitF4 fun x => ?_
  set Tf := farT (H := 6) pen0 (th1 * Real.exp (1 / 2000)) κ x with hTf
  have hTf0 : 0 ≤ Tf := farT_nonneg I3 hθ hW x
  have hT0x := hT0 x
  have hF0 : 0 ≤ Fprod digitF4 x := Finset.prod_nonneg fun j _ => digitF4_nonneg _
  have hS0 : 0 ≤ Sx x := Finset.sum_nonneg fun j _ => s_nonneg _
  have hFexp : Fprod digitF4 x ≤ Real.exp (-(1 / 2) * Sx x) := by
    unfold Fprod Sx
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => digitF4_nonneg _) fun j _ => digitF4_le_exp I _
  have hF1 : Fprod digitF4 x ≤ 1 := hFexp.trans (Real.exp_le_one_iff.2 (by linarith))
  rcases le_or_gt (Sx x) (dlt4 * ((∑ i, κ i : ℕ) : ℝ)) with hS | hS
  · have hTx := hT x hS
    rcases le_total (Sx x) (1 / 2) with h1 | h1
    · have hF7 : 1 - 3 / 2 * Sx x ≤ Fprod digitF4 x :=
        I.F03 _ (fun j => digitF4 (x j)) (fun j => 1 - Real.cos (x j)) (fun j => digitF4_nonneg _)
          (fun j => digitF4_sq I _) (fun j => s_nonneg _) h1
      have hn := farT_near_one I3 hθ hW C.two_le x
      rw [← hTf] at hn
      push_cast at hn
      have he : 1 + Sx x / 80 ≤ Real.exp (Sx x / 80) := by linarith [Real.add_one_le_exp (Sx x / 80)]
      have hTx' : Fprod digitF4 x * (1 + Sx x / 80) ≤ T x := (mul_le_mul_of_nonneg_left he hF0).trans hTx
      have hFS : 1 / 4 * Sx x ≤ Fprod digitF4 x * Sx x := mul_le_mul_of_nonneg_right (by linarith) hS0
      nlinarith
    · have he : 1 + 1 / 160 ≤ Real.exp (Sx x / 80) := by linarith [Real.add_one_le_exp (Sx x / 80)]
      have hTx' : Fprod digitF4 x * (1 + 1 / 160) ≤ T x := (mul_le_mul_of_nonneg_left he hF0).trans hTx
      nlinarith
  · have h1 : 0 ≤ (1 - 1 / 100000) * T x := mul_nonneg (by norm_num) hT0x
    rcases hF0.eq_or_lt with hF | hF
    · rw [← hF]
      have h2 : 0 ≤ 1 / 100000 * Tf := mul_nonneg (by norm_num) hTf0
      linarith
    · have hlogF : dlt4 / 2 * ((∑ i, κ i : ℕ) : ℝ) ≤ -Real.log (Fprod digitF4 x) := by
        have := Real.log_le_log hF hFexp
        rw [Real.log_exp] at this
        linarith
      have hlow := far_lower I3 P κ ((k : ℝ) + 1) (by positivity) (fun i => by exact_mod_cast C.hi i) hW (dlt4 / 2)
        (by linarith [dlt4_pos]) x hF hlogF
      rw [← hTf] at hlow
      have h5 : (100000 : ℝ) ≤ Real.exp (dlt4 / 2 * (1 / 2000) / (1 + 1 / 2000) * ((∑ i, κ i : ℕ) : ℝ)
          - 3 * ∑ i, Real.log (((κ i : ℝ) + 1) ^ 6) - (Real.log (((6 : ℕ) : ℝ) + 1) + 0) * ((k : ℝ) + 1)) := by
        calc (100000 : ℝ) = Real.exp (Real.log 100000) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (C.exponent I)
      have h6 : Fprod digitF4 x * 100000 ≤ Tf := (mul_le_mul_of_nonneg_left h5 hF0).trans hlow
      linarith

/-- Zero-mass of the far part (R10 4.4). -/
lemma far_zero (C : Cut4 κ k) (I : AllItems) {θ : ℝ} (hθ : 0 < θ) (hW : 1 ≤ B3Block.farTot (H := 6) pen0 θ κ) :
    farMu (H := 6) pen0 θ κ 0 ≤ θ ^ (∑ i, κ i) * Real.exp (1 / 10 ^ 6) ^ (∑ i, κ i) := by
  have h := far_functional I3 hθ hW (fun M => prodMu κ (fun i => typeMu (κ i) (M i)) 0) (fun _ => 1)
    (fun _ => zero_le_one) (fun M hM => by
      unfold prodMu
      refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
      have e : restr κ (0 : Fin (∑ i, κ i) → ℤ) i = 0 := rfl
      rw [e]
      change typeMu (κ i) (M i) 0 = _
      rw [I3.T06]
      unfold Neff
      simp)
  exact h.trans (mul_le_mul_of_nonneg_left (C.poly I) (pow_pos hθ _).le)

end glue

/-- The block at exponent 1, for `B3Block.IsBlock`. -/
theorem main_b3 (I : AllItems) (K : ℕ) (h120 : 120 ∣ K) (hK : 10 ^ 232 ≤ K) : ∃ τ : (Fin K → ℤ) → ℝ,
    IsBlock digitF4 6 K τ ∧ 0 < τ 0 ∧ τ 0 ≤ ((4 : ℝ) ^ (-(688 / 1000 : ℝ))) ^ K := by
  obtain ⟨R, κ, k, hKs, C⟩ := exists_cut4 K hK
  obtain ⟨μ, T, hp, hT0, hpos, hz, hT⟩ := near_K4 I K h120 (le_trans (by norm_num) hK)
  subst hKs
  set θ := th1 * Real.exp (1 / 2000) with hθd
  have hθq : th1 ≤ θ := le_mul_of_one_le_right th1_pos.le (Real.one_le_exp (by norm_num))
  have hθ : 0 < θ := lt_of_lt_of_le th1_pos hθq
  have hW : 1 ≤ farTot (H := 6) pen0 θ κ := C.farTot I hθq
  have hf := far_zero C I hθ hW
  have hf0 : 0 ≤ farMu (H := 6) pen0 θ κ 0 := (far_pair I3 hθ hW).nonneg 0
  refine ⟨_, glue4 C I hW hp hT0 hT, ?_, ?_⟩
  · have h1 : 0 < (1 - 1 / 100000) * μ 0 := mul_pos (by norm_num) hpos
    have h2 : 0 ≤ 1 / 100000 * farMu (H := 6) pen0 θ κ 0 := mul_nonneg (by norm_num) hf0
    linarith
  · set E := Real.exp (1 / 10 ^ 6)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have hr : θ * E ≤ (4 : ℝ) ^ (-(688 / 1000 : ℝ)) := by
      rw [hθd, mul_assoc, ← Real.exp_add]; exact I.K08
    have h1 : th1 ^ (∑ i, κ i) ≤ (θ * E) ^ (∑ i, κ i) :=
      pow_le_pow_left₀ th1_pos.le (hθq.trans (le_mul_of_one_le_right hθ.le hE)) _
    have h2 : (θ * E) ^ (∑ i, κ i) ≤ ((4 : ℝ) ^ (-(688 / 1000 : ℝ))) ^ (∑ i, κ i) :=
      pow_le_pow_left₀ (by positivity) hr _
    rw [← mul_pow] at hf
    linarith

theorem mainB4 (I : AllItems) : MainB4 := by
  intro K h120 hK
  obtain ⟨τ, hb, h0, hle⟩ := main_b3 I K h120 hK
  refine ⟨τ, (isBlock4_iff 1 6 K τ).2 (by simpa using hb), h0, hle.trans (le_of_eq ?_)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-! ### Lemma P -/

/-- A block is a pair. -/
lemma pair_of_block {f : ℝ → ℝ} {H n : ℕ} {μ : (Fin n → ℤ) → ℝ} (h : IsBlock f H n μ) :
    IsPair H n μ fun x => ∑ v ∈ box H n, μ v * Real.cos (∑ j, (v j : ℝ) * x j) where
  nonneg := h.nonneg
  supp := h.supp
  symm := h.symm
  one := by simpa using h.mass
  char x := by
    have hsin : ∑ v ∈ box H n, μ v * Real.sin (∑ j, (v j : ℝ) * x j) = 0 := by
      have key : ∑ v ∈ box H n, μ v * Real.sin (∑ j, (v j : ℝ) * x j) =
          ∑ v ∈ box H n, -(μ v * Real.sin (∑ j, (v j : ℝ) * x j)) := by
        refine Finset.sum_bij' (fun v _ => -v) (fun v _ => -v) ?_ ?_ ?_ ?_ ?_
        · intro v hv
          have := Fintype.mem_piFinset.1 hv
          refine Fintype.mem_piFinset.2 fun j => ?_
          have := Finset.mem_Icc.1 (this j)
          rw [Finset.mem_Icc, Pi.neg_apply]; omega
        · intro v hv
          have := Fintype.mem_piFinset.1 hv
          refine Fintype.mem_piFinset.2 fun j => ?_
          have := Finset.mem_Icc.1 (this j)
          rw [Finset.mem_Icc, Pi.neg_apply]; omega
        · simp
        · simp
        · intro v _
          rw [h.symm]
          simp [Finset.sum_neg_distrib, Real.sin_neg]
      rw [Finset.sum_neg_distrib] at key
      linarith
    have e : ∀ v : Fin n → ℤ, (μ v : ℂ) * Complex.exp ((dot v x : ℂ) * Complex.I) =
        ((μ v * Real.cos (∑ j, (v j : ℝ) * x j) : ℝ) : ℂ) + ((μ v * Real.sin (∑ j, (v j : ℝ) * x j) : ℝ) : ℂ) * Complex.I := by
      intro v
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      unfold dot
      push_cast; ring
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_sum, hsin]
    simp

/-- Lemma P for `B3Block.IsBlock` and every nonnegative `f`. -/
theorem lemmaP_gen (I : AllItems) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (H K Q : ℕ) (hQ : 2 ≤ Q) (μ : (Fin K → ℤ) → ℝ)
    (h : IsBlock f H K μ) : ∃ μ' : (Fin (∑ _i : Fin Q, K) → ℤ) → ℝ,
      IsBlock (fun x => f x ^ (1 - 1 / (Q : ℝ))) H (∑ _i : Fin Q, K) μ' ∧ μ' 0 = μ 0 ^ (Q - 1) := by
  classical
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  set T : (Fin K → ℝ) → ℝ := fun x => ∑ v ∈ box H K, μ v * Real.cos (∑ j, (v j : ℝ) * x j) with hTd
  have hp : IsPair H K μ T := pair_of_block h
  have hmaj : ∀ x, Fprod f x ≤ T x := h.major
  let κ : Fin Q → ℕ := fun _ => K
  let m : Fin Q → Fin Q → (Fin K → ℤ) → ℝ := fun r₀ r => if r = r₀ then (fun v => if v = 0 then 1 else 0) else μ
  let t : Fin Q → Fin Q → (Fin K → ℝ) → ℝ := fun r₀ r => if r = r₀ then (fun _ => 1) else T
  have hmix := I3.P03 H (∑ i, κ i) (Fin Q) Finset.univ (fun _ => (Q : ℝ)⁻¹) (fun r₀ => prodMu κ (m r₀))
    (fun r₀ => prodT κ (t r₀)) (fun _ _ => by positivity) (by simp [hQ0])
    (fun r₀ _ => I3.P02 H Q κ _ _ fun r => by
      by_cases hr : r = r₀
      · simp only [m, t, hr, ite_true]; exact I3.P07 H K
      · simp only [m, t, hr, ite_false]; exact hp)
  refine ⟨_, (I3.P08 H _ _ _ hmix).2 _ fun x => ?_, ?_⟩
  · have hF0 : ∀ r, 0 ≤ Fprod f (restr κ x r) := fun r => Finset.prod_nonneg fun j _ => hf _
    have e1 : Fprod (fun x => f x ^ (1 - 1 / (Q : ℝ))) x = (∏ r, Fprod f (restr κ x r)) ^ (1 - 1 / (Q : ℝ)) := by
      rw [← Fprod_restr κ f x]
      unfold Fprod
      exact Real.finsetProd_rpow _ _ (fun j _ => hf _) _
    rw [e1]
    refine (I.Q01 Q (fun r => Fprod f (restr κ x r)) (by omega) hF0).trans ?_
    refine Finset.sum_le_sum fun r₀ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold prodT
    refine Finset.prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
    · split_ifs
      · exact zero_le_one
      · exact hF0 r
    · by_cases hr : r = r₀
      · simp [t, hr]
      · simp only [t, hr, ite_false]; exact hmaj _
  · have e2 : ∀ r₀ : Fin Q, prodMu κ (m r₀) 0 = μ 0 ^ (Q - 1) := by
      intro r₀
      unfold prodMu
      have e3 : ∀ r, m r₀ r (restr κ (0 : Fin (∑ i, κ i) → ℤ) r) = if r = r₀ then 1 else μ 0 := by
        intro r
        have : restr κ (0 : Fin (∑ i, κ i) → ℤ) r = (0 : Fin K → ℤ) := rfl
        rw [this]
        by_cases hr : r = r₀ <;> simp [m, hr]
      rw [Finset.prod_congr rfl fun r _ => e3 r, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    change ∑ r₀, (Q : ℝ)⁻¹ * prodMu κ (m r₀) 0 = _
    simp_rw [e2]
    simp [hQ0]

theorem lemmaP (I : AllItems) : LemmaP := by
  intro H K Q τ hQ h
  have hb : IsBlock digitF4 H K τ := by simpa using (isBlock4_iff 1 H K τ).1 h
  have e : Q * K = ∑ _i : Fin Q, K := by simp
  rw [e]
  obtain ⟨τ', h1, h2⟩ := lemmaP_gen I digitF4_nonneg H K Q hQ τ hb
  exact ⟨τ', (isBlock4_iff _ H _ τ').2 h1, h2⟩

/-! ### Exponent 0.999 and T09 Theorem 2.2 -/

theorem mainB4p (I : AllItems) : MainB4p := by
  intro K hd hK
  obtain ⟨n, hn⟩ := hd
  obtain ⟨L, hL⟩ : ∃ L, L = 120 * n := ⟨_, rfl⟩
  have hKL : K = 1000 * L := by omega
  have hL1 : 10 ^ 232 ≤ L := by
    have : (10 : ℕ) ^ 235 = 1000 * 10 ^ 232 := by norm_num
    omega
  obtain ⟨τ, hb, h0, hle⟩ := mainB4 I L ⟨n, hL⟩ hL1
  obtain ⟨τ', hb', h0'⟩ := lemmaP I 6 L 1000 τ (by norm_num) hb
  rw [hKL]
  have hLr : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := le_trans (Nat.one_le_pow _ _ (by norm_num)) hL1
    exact_mod_cast this
  have hp : (1 - 1 / ((1000 : ℕ) : ℝ)) = 999 / 1000 := by norm_num
  rw [hp] at hb'
  have hpos : 0 < τ' 0 := by
    rw [h0']
    generalize 1000 - 1 = m
    positivity
  have hle' : τ' 0 ≤ (4 : ℝ) ^ (-(687 / 1000 : ℝ) * ((1000 * L : ℕ) : ℝ)) := by
    rw [h0']
    calc τ 0 ^ (1000 - 1) ≤ ((4 : ℝ) ^ (-(688 / 1000 : ℝ) * (L : ℝ))) ^ (1000 - 1) := pow_le_pow_left₀ h0.le hle _
      _ = (4 : ℝ) ^ (-(688 / 1000 : ℝ) * (L : ℝ) * ((1000 - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          norm_num
          linarith
  refine ⟨τ', hb', hpos, hle', ?_, ?_⟩
  · have hK0 : (0 : ℝ) < ((1000 * L : ℕ) : ℝ) := by push_cast; linarith
    unfold psiT
    rw [le_div_iff₀ hK0]
    have := Real.logb_le_logb_of_le (b := 4) (by norm_num) hpos hle'
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith
  · unfold lA
    rw [Finset.sum_congr rfl fun v _ => abs_of_nonneg (hb'.nonneg v), hb'.mass, Real.logb_one, zero_div]

theorem mainT22 (I : AllItems) : MainT22 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 120000 * 10 ^ 235 := ⟨_, rfl⟩
  have h1 : 120000 ∣ K := by rw [hK]; exact dvd_mul_right _ _
  have h2 : 10 ^ 235 ≤ K := by rw [hK]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  have h3 : 1 ≤ K := le_trans (by norm_num) h2
  clear hK
  obtain ⟨τ, hb, h0, -, hψ, hl⟩ := mainB4p I K h1 h2
  refine ⟨K, τ, hb, fun θ hθ1 hθ2 => ?_⟩
  have hA : (44 : ℝ) / 1000 ≤ A1star (2 * θ) (1 / 10 ^ 5) := by
    refine le_trans ?_ (le_max_left _ _)
    have hw : 6 / 5 ≤ psiw 2 := I.W01
    unfold a1
    rw [le_div_iff₀ (by norm_num)]
    push_cast
    nlinarith
  have g0 : gW 0 = 1 / 5 := rfl
  have g1 : gW 1 = 3 / 10 := rfl
  have g2 : gW 2 = 3 / 10 := rfl
  have g3 : gW 3 = 1 / 5 := rfl
  exact {
    g_nonneg := fun d => by fin_cases d <;> norm_num [gW]
    g_sum := by rw [Fin.sum_univ_four, g0, g1, g2, g3]; norm_num
    g_zero := by rw [g0]; norm_num
    g_one := by rw [g1]; norm_num
    p_pos := by norm_num
    p_lt := by norm_num
    K_pos := h3
    H_le := by norm_num
    supp := hb.supp
    even := hb.symm
    major := hb.major
    zero_pos := h0
    θ_pos := by linarith
    θ_lt := by linarith
    κ_pos := by norm_num
    A1_pos := by linarith
    ii := by linarith
    iii := by rw [hl]; linarith }

/-- **The skeleton.** -/
theorem skeleton : AllItems → MainAll := fun I => ⟨mainB4 I, lemmaP I, mainB4p I, mainT22 I, I.R01⟩

end B4Block

