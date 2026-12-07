import B3High.SkelFar

/-! # Skeleton, the neighbourhood of the origin: BT section 6 with a tile of length 400 (adapted from `B3Block.SkelNear`) -/

set_option linter.style.longLine false

open Finset B3Block

namespace B3High

/-! ### Constants -/

lemma tileM_mem : tileM ∈ types 2 400 := by
  simp [types, tileM, Fin.sum_univ_three]

lemma eta0_pos : 0 < eta0 := by unfold eta0; positivity

lemma eta0_le : eta0 ≤ 1 := by unfold eta0; norm_num

lemma tile_pair : IsPair 2 400 tileMu tileT := by
  have := pair_mix2 I (eta0_pos).le (eta0_le) (signAvg_pair I (I.P01 2 400 tileM tileM_mem)) (I.P07 2 400)
  unfold tileMu tileT
  simpa using this

lemma eta0_le_tileT (x : Fin 400 → ℝ) : eta0 ≤ tileT x := by
  have h : 0 ≤ signAvg (typeT 400 tileM) x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (by unfold typeT; positivity)
  have := mul_nonneg (sub_nonneg.2 (eta0_le)) h
  unfold tileT; linarith

lemma tileMu_zero (J : AllItems) : tileMu 0 ≤ th1 ^ 400 := by
  have hN := clsN_pos I tileM_mem
  have : tileMu 0 = (1 - eta0) * (1 / clsN 400 tileM) + eta0 := by
    unfold tileMu; rw [signAvgMu_zero, I.T06]; simp
  rw [this]
  have h3 : 0 ≤ eta0 * (1 / clsN 400 tileM) := mul_nonneg eta0_pos.le (by positivity)
  have h4 : eta0 + 1 / clsN 400 tileM ≤ th1 ^ 400 := by
    have h := J.N10
    unfold ItemN10 at h
    unfold eta0 clsN
    rw [I.T01 2 400 tileM tileM_mem]
    exact h
  linarith

lemma tile1 (J : AllItems) (x : Fin 400 → ℝ) (j₀ : Fin 400) (hx : ∀ j, j ≠ j₀ → x j = 0) :
    typeT 400 tileM x = (1 - 27 / 100 * (1 - Real.cos (x j₀))) ^ 2 :=
  J.N02 400 54 292 (by norm_num) (by norm_num) (by norm_num) x j₀ hx

lemma tile_single (J : AllItems) (x : Fin 400 → ℝ) (j : Fin 400) (hx : ∀ i, i ≠ j → x i = 0) :
    tileT x = rhoT (x j) := by
  unfold tileT rhoT
  rw [signAvg_const _ _ ((1 - 27 / 100 * (1 - Real.cos (x j))) ^ 2)]
  intro e
  rw [tile1 J _ j fun i hi => by rw [hx i hi, mul_zero]]
  rcases Int.units_eq_one_or (e j) with h | h <;> simp [h]

/-- BT Lemma 6 for the tile. -/
lemma tile_log (J : AllItems) (x : Fin 400 → ℝ) :
    ∑ j, Real.log (rhoT (x j)) - 16 / eta0 ^ 2 * ∑ q ∈ (Finset.univ : Finset (Fin 400)).offDiag,
      (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (tileT x) := by
  have h := tile_log_gen I tileM_mem (eta0_pos) (eta0_le) tileT (fun _ => rfl) (tile_pair).one (eta0_le_tileT) x
  have e2 : ∀ j, (tileT fun i => if i = j then x i else 0) = rhoT (x j) := by
    intro j
    rw [tile_single J _ j fun i hi => ite_eq_right hi, ite_eq_left rfl]
  simp_rw [e2] at h
  exact h

/-- BT 6.4: the near-origin law (the tile length is a variable, so that nothing is evaluated). -/
theorem near_gen (n b : ℕ) (hb : b = 400) (hn : 1 ≤ n) (tMu : (Fin b → ℤ) → ℝ) (tT : (Fin b → ℝ) → ℝ)
    (hpair : IsPair 2 b tMu tT) (hzero : tMu 0 ≤ th1 ^ b) (hge : ∀ y, eta0 ≤ tT y)
    (hlog : ∀ x : Fin b → ℝ, ∑ j, Real.log (rhoT (x j)) - 16 / eta0 ^ 2 *
      ∑ q ∈ (Finset.univ : Finset (Fin b)).offDiag, (1 - Real.cos (x q.1)) * (1 - Real.cos (x q.2)) ≤ Real.log (tT x)) :
    ∃ (μ : (Fin (∑ _i : Fin n, b) → ℤ) → ℝ) (T : (Fin (∑ _i : Fin n, b) → ℝ) → ℝ),
      IsPair 2 (∑ _i : Fin n, b) μ T ∧ (∀ x, 0 ≤ T x) ∧ μ 0 ≤ th1 ^ (∑ _i : Fin n, b) ∧
      ∀ x, Sx x ≤ dlt * ((∑ _i : Fin n, b : ℕ) : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x := by
  have he := eta0_pos
  have hbr : (b : ℝ) = 400 := by rw [hb]; norm_num
  have h8 := I.N08 I.N06 (I.N07 I.T13) n b tT (fun θ => Real.log (rhoT θ)) (16 / eta0 ^ 2) (by omega) hn (by positivity)
    (fun y => lt_of_lt_of_le he (hge y)) hlog
  refine ⟨permAvgMu (prodMu (fun _ : Fin n => b) fun _ => tMu), permAvg (prodT (fun _ : Fin n => b) fun _ => tT),
    permAvg_pair I (I.P02 2 n _ _ _ fun _ => hpair), fun x => (h8 x).1.le, ?_, ?_⟩
  · rw [permAvgMu_zero]
    unfold prodMu
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (hpair).nonneg _) fun i _ => hzero
  · intro x hx
    obtain ⟨hpos, hle⟩ := h8 x
    have hf0 : ∀ θ, 0 ≤ digitF θ := fun θ => abs_nonneg _
    have hFn : 0 ≤ Fprod digitF x := Finset.prod_nonneg fun j _ => hf0 (x j)
    rcases hFn.eq_or_lt with hF | hF
    · rw [← hF, zero_mul]; exact hpos.le
    have hfk : ∀ k, 0 < digitF (x k) := fun k => by
      refine lt_of_le_of_ne (hf0 _) fun h0 => ?_
      unfold Fprod at hF
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0.symm] at hF
      exact lt_irrefl _ hF
    have hmarg : ∀ k, Real.log (digitF (x k)) + (1 - Real.cos (x k)) / 40 ≤ Real.log (rhoT (x k)) := by
      intro k
      set s := 1 - Real.cos (x k) with hs
      have hs0 : 0 ≤ s := by linarith [Real.cos_le_one (x k)]
      have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos (x k)]
      have h9 := I.N09 s hs0 hs2
      have hfs : digitF (x k) = |1 - (3 / 5 : ℝ) * s| := by unfold digitF; congr 1; rw [hs]; ring
      have hr : (1 - 27 / 100 * s) ^ 2 ≤ rhoT (x k) := by
        unfold rhoT
        rw [← hs]
        have h1 : (1 - 27 / 100 * s) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      rw [← hfs] at h9
      calc _ = Real.log (digitF (x k) * Real.exp (s / 40)) := by
            rw [Real.log_mul (hfk k).ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ _ := Real.log_le_log (mul_pos (hfk k) (Real.exp_pos _)) (h9.trans hr)
    have hsum : Real.log (Fprod digitF x) + Sx x / 40 ≤ ∑ k, Real.log (rhoT (x k)) := by
      unfold Fprod Sx
      rw [Real.log_prod fun k _ => (hfk k).ne', Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hmarg k
    have hS0 : 0 ≤ Sx x := Finset.sum_nonneg fun k _ => by linarith [Real.cos_le_one (x k)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK : ((∑ _i : Fin n, b : ℕ) : ℝ) = n * 400 := by push_cast; simp [hbr]
    have hrem : 16 / eta0 ^ 2 * ((b : ℝ) - 1) / ((n : ℝ) * (b : ℝ) - 1) * Sx x ^ 2 ≤ Sx x / 80 := by
      rw [hK] at hx
      unfold dlt at hx
      rw [hbr]
      have hden : (0 : ℝ) < (n : ℝ) * 400 - 1 := by linarith
      have hx' : Sx x * 1021440 ≤ eta0 ^ 2 * (n * 400) := by
        have := mul_le_mul_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 1021440)
        calc _ ≤ _ := this
          _ = _ := by field_simp
      rw [div_mul_eq_mul_div, div_le_iff₀ hden, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 : Sx x * (Sx x * 1021440) ≤ Sx x * (eta0 ^ 2 * (n * 400)) := mul_le_mul_of_nonneg_left hx' hS0
      have h4 : Sx x * eta0 ^ 2 * (n * 400) ≤ Sx x * eta0 ^ 2 * (2 * (n * 400 - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hfin : Real.log (Fprod digitF x) + Sx x / 80 ≤
        Real.log (permAvg (prodT (fun _ : Fin n => b) fun _ => tT) x) := by
      refine le_trans ?_ hle
      linarith
    have := Real.exp_le_exp.2 hfin
    rwa [Real.exp_add, Real.exp_log hF, Real.exp_log hpos] at this

theorem near (J : AllItems) (n b : ℕ) (hb : b = 400) (hn : 1 ≤ n) :
    ∃ (μ : (Fin (∑ _i : Fin n, b) → ℤ) → ℝ) (T : (Fin (∑ _i : Fin n, b) → ℝ) → ℝ),
      IsPair 2 (∑ _i : Fin n, b) μ T ∧ (∀ x, 0 ≤ T x) ∧ μ 0 ≤ th1 ^ (∑ _i : Fin n, b) ∧
      ∀ x, Sx x ≤ dlt * ((∑ _i : Fin n, b : ℕ) : ℝ) → Fprod digitF x * Real.exp (Sx x / 80) ≤ T x := by
  have hb' := hb
  subst hb'
  exact near_gen n _ hb hn tileMu tileT (tile_pair) (tileMu_zero J) (eta0_le_tileT) (tile_log J)

end B3High
